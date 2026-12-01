"""Generate the Lean bridges from prime-tag blocks to every numeric endpoint row."""
from argparse import ArgumentParser
from pathlib import Path
import json


# Directly reducing the full prefix is fast for short inputs. The larger
# prefixes are reduced after every short block to bound kernel memory.
MODULAR_PREFIX_THRESHOLD = 280_000


def write_modular_prefixes(folder, shards):
    lines = [*(f"import PrimeSegments{shard['name']}" for shard in shards),
             "import StreamingRows", "", "namespace GoldbachFinite",
             "set_option maxRecDepth 40000", "set_option Elab.async false", ""]
    previous = -1
    for shard in shards:
        for p in shard["endpoints"]:
            if p == previous:
                continue
            length = p - previous
            start = previous + 1
            word = f"segmentTo{p}"
            name = f"modularPrefix{p}"
            if previous < 0:
                lines.extend([
                    f"def {name} (d : ℕ) : ℕ := {word} % (radix^d-1)",
                    f"theorem {name}_ok (d : ℕ) : packRun millionCompositeBits 0 {p+1} % (radix^d-1) = {name} d :=",
                    f"  congrArg (fun v : ℕ => v % (radix^d-1)) {word}_ok"])
            else:
                lines.extend([
                    f"def {name} (d : ℕ) : ℕ := nextCode d {start} (modularPrefix{previous} d) {word}",
                    f"theorem {name}_ok (d : ℕ) : packRun millionCompositeBits 0 {p+1} % (radix^d-1) = {name} d :=",
                    f"  update_row_code (bits:=millionCompositeBits) (l:={start}) (m:={length}) (d:=d)",
                    f"    (old:=modularPrefix{previous} d) (block:={word}) (new:={name} d)",
                    f"    (modularPrefix{previous}_ok d) {word}_ok rfl"])
            previous = p
    lines.extend(["end GoldbachFinite", ""])
    (folder / "ModularPrefixes.lean").write_text("\n".join(lines))


def write_shard(folder,shard,previous):
    name=shard['name']
    ends=shard['endpoints']
    p0=ends[0]
    prior=previous['name'] if previous is not None else None
    lines=['import StreamingRows',f'import PrimeSegments{name}',f'import FullWindowData{name}']
    modular_prefix = p0 >= MODULAR_PREFIX_THRESHOLD
    if modular_prefix: lines.append('import ModularPrefixes')
    if prior is not None: lines.append(f'import FullWindowRows{prior}')
    lines.extend(['', '/-! Direct validation of the starting row and all shifted block updates. -/',
                  f'namespace GoldbachFinite.Shard{name}','set_option maxHeartbeats 0',
                  'set_option maxRecDepth 40000','set_option Elab.async false',''])
    if prior is None:
        prefix=f'segmentTo{p0}';presuffix=f'segmentTo{p0}_ok'
        lines.extend([f'private theorem first_checks : ∀ d ∈ moduli, {prefix} % (radix^d-1) = rowCode {p0} d := by decide +kernel',
                      f'private theorem raw{p0} (d : ℕ) (hd : d∈moduli) : packRun millionCompositeBits 0 {p0+1} % (radix^d-1) = rowCode {p0} d := by',
                      f'  rw [{presuffix}]; exact first_checks d hd'])
    else:
        prefix=f'GoldbachFinite.Shard{prior}.lastWord'
        presuffix=f'GoldbachFinite.Shard{prior}.lastWord_ok'
        old=f'GoldbachFinite.Shard{prior}'
        anchor_value=f'modularPrefix{p0} d' if modular_prefix else f'{prefix} % (radix^d-1)'
        anchor_proof=f'modularPrefix{p0}_ok d' if modular_prefix else presuffix
        lines.extend([
          f'private theorem same_anchor : ∀ d ∈ moduli, d∈{old}.moduli → {old}.rowCode {p0} d = rowCode {p0} d := by decide +kernel',
          f'private theorem new_anchor : ∀ d ∈ moduli, d∉{old}.moduli → {anchor_value} = rowCode {p0} d := by decide +kernel',
          f'private theorem raw{p0} (d : ℕ) (hd : d∈moduli) : packRun millionCompositeBits 0 {p0+1} % (radix^d-1) = rowCode {p0} d := by',
          f'  by_cases h : d∈{old}.moduli',
          f'  · exact ({old}.lastRaw d h).trans (same_anchor d hd h)',
          f'  · rw [{anchor_proof}]; exact new_anchor d hd h'])
    before=p0
    for p in ends[1:]:
        l=before+1;m=p-before
        short=f'segmentTo{p}'
        lines.extend([
          f'private theorem checks{p} : ∀ d ∈ moduli, nextCode d {l} (rowCode {before} d) {short} = rowCode {p} d := by decide +kernel',
          f'private theorem raw{p} (d : ℕ) (hd : d∈moduli) : packRun millionCompositeBits 0 {p+1} % (radix^d-1) = rowCode {p} d :=',
          f'  update_row_code (bits:=millionCompositeBits) (l:={l}) (m:={m}) (d:=d) (old:=rowCode {before} d) (block:={short}) (new:=rowCode {p} d)',
          f'    (raw{before} d hd) {short}_ok (checks{p} d hd)',
          f'private def pref{p} : ℕ := mergeDigits {l} {prefix} {short}',
          f'private theorem pref{p}_ok : packRun millionCompositeBits 0 {p+1} = pref{p} :=',
          f'  merge_runs (bits:=millionCompositeBits) (lo:=0) (l:={l}) (m:={m}) (v:={prefix}) (w:={short}) {presuffix} {short}_ok'])
        before=p;prefix=f'pref{p}';presuffix=f'pref{p}_ok'
    last=ends[-1]
    lines.extend([f'def lastWord : ℕ := {prefix}',
                  f'theorem lastWord_ok : packRun millionCompositeBits 0 {last+1} = lastWord := {presuffix}',
                  f'theorem lastRaw (d : ℕ) (hd : d∈moduli) : packRun millionCompositeBits 0 {last+1} % (radix^d-1) = rowCode {last} d := raw{last} d hd',
                  '', 'theorem rows_ok : RowsCorrect := by',
                  '  intro P hP d hd a ha',
                  '  have hend : ∀ p ∈ endpoints, '+' ∨ '.join(f'p={p}' for p in ends)+' := by decide +kernel',
                  '  rcases hend P hP with '+' | '.join('rfl' for _ in ends)])
    for p in ends:
        lines.append(f'  · exact hist_from_code (N:=1000000) (P:={p}) (d:=d) (a:=a) (bits:=millionCompositeBits) (code:=rowCode {p} d) (by decide) (by decide) (by omega) ha million_composite_bits_ok (raw{p} d hd)')
    lines.extend(['',f'#print axioms GoldbachFinite.Shard{name}.rows_ok',f'end GoldbachFinite.Shard{name}'])
    (folder/f'FullWindowRows{name}.lean').write_text('\n'.join(lines)+'\n')


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('directory',type=Path)
    p.add_argument('--windows',type=Path,default=Path(__file__).with_name('full')/'windows.json')
    args=p.parse_args();args.directory.mkdir(parents=True,exist_ok=True)
    shards=json.loads(args.windows.read_text())['shards']
    write_modular_prefixes(args.directory,shards)
    for i,shard in enumerate(shards): write_shard(args.directory,shard,shards[i-1] if i else None)


if __name__=='__main__': main()
