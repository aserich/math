"""Check coverage of explicit theorem and lemma commands in this project's sources."""
from pathlib import Path
import re


def require(ok, message):
    if not ok:
        raise SystemExit(message)


root = Path(__file__).resolve().parent
entries = (root / "INDEX.tsv").read_text(encoding="utf-8").splitlines()
require(entries[0] == "declaration\tsource\tfirst_line\tlast_line", "Invalid index header")
names = re.findall(r"^  \x60\x60([^,\s]+),?$", (root / "Audit.lean").read_text(encoding="utf-8"), re.M)
require(names and names == sorted(set(names)), "Repeated or unsorted audit roots")
rows = [line.split("\t") for line in entries[1:]]
require([row[0] for row in rows] == names, "Index and audit roots disagree")
namespace = names[0].split(".")[0]
commands = re.compile(
    r"^\s*(?:@\[[^]]+\]\s+)?(?:(?:private|protected|public)\s+)?"
    r"(?:theorem|lemma)\s+([^\s(:]+)"
)
sources = {p.relative_to(root).as_posix(): p.read_text(encoding="utf-8").splitlines()
           for p in (root / namespace).rglob("*.lean")}
declared = {(path, i): m[1] for path, lines in sources.items()
            for i, line in enumerate(lines, start=1) if (m := commands.match(line))}
unseen = set(declared)
for name, path, start, end in rows:
    require(path in sources, f"Source missing for {name}")
    a, b = int(start), int(end)
    require(1 <= a <= b <= len(sources[path]), f"Bad range for {name}")
    found = [(path, i) for i in range(a, b + 1) if (path, i) in declared]
    require(len(found) == 1 and found[0] in unseen, f"Incorrect source range for {name}")
    key = found[0]
    require(name.endswith("." + declared[key]), f"Name mismatch for {name}")
    unseen.remove(key)
require(not unseen, f"Unlisted source statements at {sorted(unseen)[:8]}")
print(f"Verified the index of {len(names)} explicit theorems and lemmas in {len(sources)} modules.")
