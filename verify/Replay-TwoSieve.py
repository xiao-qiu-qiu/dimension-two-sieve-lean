"""Inspect and replay the three Lean 4.36.0 dimension-two sieve theorems."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


TARGETS = ("TwoSieve.lower_sieve_4210", "TwoSieve.two_class_cover_4210", "TwoSieve.martin_4210")
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
EXPORT = Path(__file__).resolve().with_name("two-sieve-export.jsonl")


def inspect_export(path, expected_hash):
    digest = hashlib.sha256()
    names = [()]
    axioms = set()
    found = set()
    count = 0
    with path.open("rb") as stream:
        header = stream.readline()
        digest.update(header)
        meta = json.loads(header)["meta"]
        if meta["lean"]["version"] != "4.36.0" or meta["format"]["version"] != "3.1.0":
            raise ValueError("Expected Lean 4.36.0 export format 3.1.0")
        for line in stream:
            digest.update(line)
            if not line.startswith((b'{"in":', b'{"thm":', b'{"axiom":')):
                continue
            record = json.loads(line)
            if "in" in record:
                if record["in"] != len(names):
                    raise ValueError("Unexpected name index")
                part = record.get("str", record.get("num"))
                names.append(names[part["pre"]] + (str(part.get("str", part.get("i"))),))
                continue
            if "axiom" in record:
                entry = record["axiom"]
                name = ".".join(names[entry["name"]])
                if name not in AXIOMS or entry["isUnsafe"] or name in axioms:
                    raise ValueError(f"Unexpected axiom {name}")
                axioms.add(name)
                continue
            count += 1
            entry = record["thm"]
            name = ".".join(names[entry["name"]])
            if name in TARGETS:
                if name in found or "value" not in entry:
                    raise ValueError(f"Invalid target {name}")
                found.add(name)
    if found != set(TARGETS) or axioms != AXIOMS:
        raise ValueError(f"Missing theorems {set(TARGETS) - found} or axioms {AXIOMS - axioms}")
    checksum = digest.hexdigest()
    if expected_hash and checksum != expected_hash.lower():
        raise ValueError(f"SHA256 mismatch {checksum}")
    print(f"SHA256 {checksum}")
    print(f"{path.stat().st_size} bytes, {count} theorem entries")
    print("Targets", ", ".join(TARGETS))
    print("Axioms", ", ".join(sorted(axioms)), flush=True)
    return checksum


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("file", type=Path, nargs="?", default=EXPORT)
    parser.add_argument("--bin", type=Path, help="Lean 4.36.0 bin directory")
    parser.add_argument("--sha256")
    parser.add_argument("--inspect-only", action="store_true")
    args = parser.parse_args()
    path = args.file.resolve()
    digest_file = path.with_suffix(".sha256")
    expected = args.sha256
    if not expected and digest_file.is_file():
        expected = digest_file.read_text(encoding="ascii").split()[0]
    inspect_export(path, expected)
    if args.inspect_only:
        return
    checker = shutil.which("leanchecker", path=str(args.bin.resolve()) if args.bin else None)
    if checker is None:
        parser.error("Set --bin to the Lean 4.36.0 bin directory")
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    env["LEAN_NUM_THREADS"] = "1"
    with tempfile.TemporaryDirectory(prefix="two-sieve-") as empty:
        subprocess.run([str(Path(checker).resolve()), "--from-export", str(path)],
                       check=True, cwd=empty, env=env)


if __name__ == "__main__":
    main()
