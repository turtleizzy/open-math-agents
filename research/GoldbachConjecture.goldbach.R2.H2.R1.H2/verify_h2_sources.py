#!/usr/bin/env python3
"""Verify the source inventory in the signed weighted Goldbach certificate."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", type=Path, help="Checkout containing the pinned Goldbach reductions")
    parser.add_argument("--regenerate", action="store_true", help="Regenerate and verify every compiled finite source")
    parser.add_argument("--require-git-objects", action="store_true",
                        help="Reverify each Git blob in the recorded public and fork commits")
    args = parser.parse_args()
    manifest = json.loads((HERE / "full-source-manifest.json").read_text())
    root = HERE.parent.parent
    repo = args.repository or (root if (root / "reductions").is_dir() else root / "open-math-agents")
    for name, wanted in manifest["package_inputs"].items():
        path = HERE / name
        if not path.is_file() or digest(path.read_bytes()) != wanted:
            raise SystemExit(f"Input hash mismatch: {name}")
    for name, data in manifest["reduction_sources"].items():
        revision = data["revision"]
        expected_blob = data["git_blob"]
        object_name = f"{revision}:{name}"
        probe = subprocess.run(["git","-C",repo,"rev-parse","--verify",object_name],
                               text=True, capture_output=True)
        if probe.returncode == 0:
            if probe.stdout.strip() != expected_blob:
                raise SystemExit(f"Unexpected Git blob at {object_name}")
            contents = subprocess.check_output(["git","-C",repo,"cat-file","blob",object_name])
        elif args.require_git_objects:
            raise SystemExit(f"Missing Git object {object_name} from {data['repository']}.")
        else:
            contents = None
            candidates = [repo/name]
            if "bundled_path" in data:
                candidates.append(HERE/data["bundled_path"])
            for candidate in candidates:
                if candidate.is_file() and digest(candidate.read_bytes()) == data["sha256"]:
                    contents = candidate.read_bytes()
                    break
            if contents is None:
                raise SystemExit(f"Missing pinned source {object_name}.")
        if digest(contents) != data["sha256"]:
            raise SystemExit(f"Reduction source hash mismatch: {object_name}")
    print(f'Verified {len(manifest["package_inputs"])} package inputs, two public catalogue reductions, '
          'and one proposed fork reduction.', flush=True)
    if args.regenerate:
        from check_full_finite import prepare, required_modules
        with tempfile.TemporaryDirectory(prefix="goldbach-source-audit-") as temp:
            paths = prepare(Path(temp), repo.resolve())
            actual = {name: digest(paths[name].read_bytes()) for name in required_modules(paths)}
            if actual != manifest["compiled_finite_sources"]:
                changed = sorted(name for name in actual.keys() | manifest["compiled_finite_sources"].keys()
                                 if actual.get(name) != manifest["compiled_finite_sources"].get(name))
                raise SystemExit("Regenerated source mismatch: " + ", ".join(changed))
            print(f"Verified all {len(actual)} regenerated and imported finite modules.")


if __name__ == "__main__":
    main()
