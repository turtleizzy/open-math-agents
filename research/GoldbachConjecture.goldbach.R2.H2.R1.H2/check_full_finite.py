#!/usr/bin/env python3
"""Generate and rebuild the exact, finite Goldbach progression estimate from clean local sources."""
import argparse
import concurrent.futures as cf
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
FORMAL_PIN = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
# This is the commit of turtleizzy's proposed reduction.
PROJECT_PIN = '4ac919ed33bcfd1a148ecd889c84ad1455473d17'
CATALOGUE_PIN = 'fa8dd2e94d8ffad3d9167d7123d8c46a0325382b'
FORK_SUFFIX = 'R2.H2.R1.H2.R1'
REDUCTIONS = {
    'R2': 'f5ce0ca80a211f25c0407a0d951fd708de33d46af9e95119b8dc142a224826d8',
    'R2.H2.R1': '3e114676338f58243c3112dcad8db1a3fcc1bdb63d6cc689e40dd2e539776643',
    'R2.H2.R1.H2.R1': '29aad3ba50baac08416937b7c5c503c09d114cf24f3881ec6e31876ee64ced7d',
}
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}
REPORT = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]")
INPUTS = (
    'FiniteLog', 'PrimeBitmap', 'FiniteProgression', 'FiniteWindow', 'PackedHistogram',
    'PackedPrimes', 'WindowArithmetic', 'WindowBranch', 'FullWindowVerification',
    'StreamingRows', 'FullFinite',
)
TARGETS = {'GoldbachFinite.all_finite_inputs', 'GoldbachFinite.original_step_of_ordinary_H2'}


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def git(directory, *args):
    return subprocess.check_output(['git', '-C', str(directory), *args], text=True).strip()


def check_tools(args):
    repo = args.repository.resolve()
    formal = args.formal_conjectures.resolve()
    if git(formal, 'rev-parse', 'HEAD') != FORMAL_PIN:
        raise ValueError(f'Use the pinned Formal Conjectures checkout {FORMAL_PIN}.')
    pinned = (formal/'lean-toolchain').read_text().strip()
    toolchain = pinned.replace('/', '--').replace(':', '---')
    choices = [args.lean] if args.lean else [
        formal.parent/'elan/toolchains'/toolchain/'bin/lean',
        Path(os.getenv('ELAN_HOME', Path.home()/'.elan'))/'toolchains'/toolchain/'bin/lean',
        Path(shutil.which('lean') or 'lean')]
    lean = next((p.resolve() for p in choices if p.is_file()), None)
    if lean is None:
        raise ValueError('Pass the pinned Lean executable using --lean.')
    version = subprocess.check_output([lean, '--version'], text=True).strip()
    if pinned.rsplit(':v', 1)[1] not in version.split(',')[0]:
        raise ValueError(f'{version} is incompatible with {pinned}.')
    libraries = [formal/'.lake/build/lib/lean', *sorted((formal/'.lake/packages').glob('*/.lake/build/lib/lean'))]
    if not any((p/'Mathlib.olean').exists() for p in libraries):
        raise ValueError('Missing prebuilt mathlib in the pinned checkout.')
    return repo, formal, lean, version, libraries


def stage_reductions(src, repo):
    parent = src/'OMAReductions'
    parent.mkdir(parents=True, exist_ok=True)
    for suffix, digest in REDUCTIONS.items():
        problem = 'GoldbachConjecture.goldbach.'+suffix
        rel = f'reductions/{problem}.lean'
        candidates = [repo/rel]
        revision = CATALOGUE_PIN
        if suffix == FORK_SUFFIX:
            candidates.append(HERE/'proposed'/(problem+'.lean'))
            revision = PROJECT_PIN
        source = next((p for p in candidates if p.is_file() and sha256(p)==digest), None)
        if source:
            contents = source.read_bytes()
        else:
            contents = subprocess.check_output(['git', '-C', repo, 'show', f'{revision}:{rel}'])
        if hashlib.sha256(contents).hexdigest() != digest:
            raise ValueError(f'Unexpected source for {problem} at {revision}.')
        (parent/('R_'+problem.replace('.', '_')+'.lean')).write_bytes(contents)


def prepare(src, repo):
    stage_reductions(src, repo)
    for name in INPUTS:
        shutil.copyfile(HERE/(name+'.lean'), src/(name+'.lean'))
    generators = [('generate_window_rows.py', ['--directory', str(src)]),
                  ('generate_full_windows.py', ['--directory', str(src)]),
                  ('generate_full_prime_data.py', [str(src)]),
                  ('generate_streaming_rows.py', [str(src)])]
    for script, argv in generators:
        subprocess.run([sys.executable, str(HERE/script), *argv], check=True, stdout=subprocess.DEVNULL)
    return {'.'.join(p.relative_to(src).with_suffix('').parts): p for p in src.rglob('*.lean')}


def required_modules(sources):
    all_deps = {}
    for name, path in sources.items():
        imports = re.findall(r'^import\s+([\w.]+)', path.read_text(), re.M)
        all_deps[name] = {d for d in imports if d in sources}
    used = set()
    def visit(name):
        if name not in used:
            used.add(name)
            for dep in all_deps[name]:
                visit(dep)
    visit('FullFinite')
    return {m: all_deps[m] for m in used}


def priority(name):
    # Keep the sequential endpoint verification moving as the parallel numerical checks run.
    for i, prefix in enumerate(('FullWindowRows', 'FullWindowData', 'PrimeSegments', 'FullWindowChecks')):
        if name.startswith(prefix) and name[len(prefix):].isdigit():
            return int(name[len(prefix):]), i
    return -1, 0


def compile_module(src, lib, logs, env, lean, sources, name, cap_mib):
    path = sources[name]
    target = (lib/path.relative_to(src)).with_suffix('.olean')
    target.parent.mkdir(parents=True, exist_ok=True)
    command = [str(lean), '-j1', '-R', str(src), '-o', str(target), str(path)]
    log = logs/(name+'.txt')
    beg = time.monotonic()
    peak = 0
    with log.open('w') as out:
        # Lean is invoked directly, so its own process includes all worker threads.
        with subprocess.Popen(command, stdout=out, stderr=subprocess.STDOUT, env=env) as child:
            try:
                while child.poll() is None:
                    try:
                        status = Path(f'/proc/{child.pid}/status').read_text()
                        kib = sum(int(n) for n in re.findall(r'^(?:RssAnon|VmSwap):\s+(\d+) kB', status, re.M))
                        peak = max(peak, kib)
                        if kib > cap_mib*1024:
                            raise MemoryError(f'{name} exceeded {cap_mib} MiB private memory.')
                    except FileNotFoundError:
                        pass
                    time.sleep(0.3)
            finally:
                if child.poll() is None:
                    child.terminate()
                    try:
                        child.wait(2)
                    except subprocess.TimeoutExpired:
                        child.kill()
                        child.wait()
            if child.returncode:
                raise RuntimeError(f'{name} failed: {log.read_text()[-3000:]}')
    text = log.read_text()
    if 'sorryAx' in text or 'declaration uses `sorry`' in text:
        raise RuntimeError(f'{name} reports an unfinished proof.')
    axioms = {t: sorted(v.split(', ')) for t,v in REPORT.findall(text)}
    if any(set(v) - STANDARD for v in axioms.values()):
        raise RuntimeError(f'{name} uses an unexpected axiom: {axioms}.')
    return dict(source_sha256=sha256(path), seconds=round(time.monotonic()-beg,2),
                peak_private_mib=(peak+1023)//1024, axioms=axioms)


def build(args, directory):
    repo, formal, lean, version, libraries = check_tools(args)
    src, lib, logs = [directory/d for d in ('src','lib','logs')]
    for d in (src, lib, logs): d.mkdir()
    sources = prepare(src, repo)
    deps = required_modules(sources)
    names = set(deps)
    shards = json.loads((HERE/'full/windows.json').read_text())['shards']
    for sh in shards:
        for prefix in ('FullWindowRows','FullWindowChecks','FullWindowData','PrimeSegments'):
            assert prefix+sh['name'] in names
    env = {**os.environ, 'LEAN_PATH':os.pathsep.join(map(str, [lib, *libraries]))}
    outstanding = {}
    done = {}
    waiting = set(names)
    print(f'Rebuilding {len(names)} modules in {directory}', flush=True)
    with cf.ThreadPoolExecutor(max_workers=args.jobs) as executor:
        while waiting or outstanding:
            ready = sorted((n for n in waiting if deps[n] <= done.keys()), key=priority)
            active_limit = args.jobs
            if args.jobs_file is not None:
                active_limit = max(1, min(active_limit,int(args.jobs_file.read_text().strip())))
            while ready and len(outstanding)<active_limit:
                name=ready.pop(0)
                waiting.remove(name)
                task=executor.submit(compile_module,src,lib,logs,env,lean,sources,name,args.memory_mib)
                outstanding[task]=name
            if not outstanding:
                raise RuntimeError(f'Unsatisfied dependencies: {sorted(waiting)}')
            finished,_=cf.wait(outstanding,return_when=cf.FIRST_COMPLETED)
            for future in finished:
                name=outstanding.pop(future)
                done[name]=future.result()
                print(f'[{len(done)}/{len(names)}] {name}: {done[name]["seconds"]:.1f}s, '
                      f'{done[name]["peak_private_mib"]} MiB private',flush=True)
    if set(done['FullFinite']['axioms']) != TARGETS:
        raise RuntimeError('The aggregate did not print both exact theorem axiom reports.')
    for axioms in done['FullFinite']['axioms'].values():
        if set(axioms)!=STANDARD: raise RuntimeError(f'Unexpected final axioms {axioms}')
    return dict(proposed_fork_commit=PROJECT_PIN, public_catalogue_commit=CATALOGUE_PIN, formal_conjectures_commit=FORMAL_PIN, lean=version,
                manifest_sha256=sha256(HERE/'full/windows.json'), modules=done)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    workspace=HERE.parent.parent
    default_repo = workspace if (workspace/'reductions').is_dir() else workspace/'open-math-agents'
    ap.add_argument('--repository',type=Path,default=os.getenv('OMA_REPO',default_repo))
    ap.add_argument('--formal-conjectures',type=Path,default=os.getenv('OMA_FC'),
                    help='Defaults to the repository .oma/formal-conjectures or workspace .tooling/formal-conjectures')
    ap.add_argument('--lean',type=Path)
    ap.add_argument('--jobs',type=int,default=4)
    ap.add_argument('--jobs-file',type=Path,help='Optional file containing the current concurrency limit, up to --jobs')
    ap.add_argument('--memory-mib',type=int,default=2400,help='Private-memory limit per Lean worker, including swap')
    ap.add_argument('--build-dir',type=Path,help='An empty directory for retaining all source, oleans and logs')
    ap.add_argument('--json',type=Path,help='Destination for the exact checks and source hashes')
    args=ap.parse_args()
    if args.formal_conjectures is None:
        candidates = [args.repository/'.oma/formal-conjectures', workspace/'.tooling/formal-conjectures']
        args.formal_conjectures = next((p for p in candidates if (p/'lean-toolchain').exists()), candidates[0])
    if args.jobs<1 or args.memory_mib<1: ap.error('The job count and memory limit must be positive.')
    if args.build_dir:
        args.build_dir.mkdir(exist_ok=True,parents=True)
        if any(args.build_dir.iterdir()): ap.error('--build-dir must be empty for a clean rebuild.')
        result=build(args,args.build_dir.resolve())
    else:
        with tempfile.TemporaryDirectory(prefix='goldbach-finite-') as tmp:
            result=build(args,Path(tmp))
    if args.json: args.json.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    print(result['modules']['FullFinite']['axioms'])


if __name__=='__main__': main()
