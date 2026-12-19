#!/usr/bin/env python3
"""Materialize only the upstream modules listed in the pinned manifest."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

REVISION = "d8a83e95f2784780115951f4e26343f0de305676"
MANIFEST = Path(__file__).with_name("upstream.sha256")


def materialize(root, key):
    expected, name = key.split()
    if not name.startswith("OAI/Probability/DilutedSpin/") or ".." in Path(name).parts:
        raise ValueError(f"Unexpected manifest path {name}")
    dest = root / name
    if dest.exists():
        data = dest.read_bytes()
    else:
        url = f"https://raw.githubusercontent.com/openai/math/{REVISION}/lean/{name}"
        data = subprocess.check_output(
            ["curl", "-fsSL", "--retry", "4", "--max-time", "120", url]
        )
    if sha256(data).hexdigest() != expected:
        raise ValueError(f"SHA256 mismatch for {name}. Kept the working tree unchanged for this file.")
    if not dest.exists():
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)


def main():
    if len(sys.argv) != 2:
        raise SystemExit("Pass the local build directory")
    root = Path(sys.argv[1])
    keys = MANIFEST.read_text().splitlines()
    with ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(lambda key: materialize(root, key), keys))
    print(f"Checked SHA256 for {len(keys)} OpenAI modules at {REVISION}")


if __name__ == "__main__":
    main()
