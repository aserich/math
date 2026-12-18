"""Cross-check manuscript inputs, internal references, bibliography and local links."""

import re
from collections import Counter
from pathlib import Path

root = Path(__file__).resolve().parents[1]
seen = set()


def read(stem):
    if stem in seen:
        raise ValueError(f"duplicate input {stem}")
    seen.add(stem)
    s = (root / "tex" / (stem + ".tex")).read_text()
    s = re.sub(r"(?<!\\)%.*", "", s)
    return re.sub(r"\\input\{([^}]+)\}", lambda m: read(m[1]), s)


src = read("hj")
if seen != {p.stem for p in (root / "tex").glob("*.tex")}:
    raise ValueError("unreferenced TeX source")


def keys(kind, defn, use):
    target = Counter(re.findall(defn, src))
    refs = {item.strip() for group in re.findall(use, src) for item in group.split(",")}
    bad = {k for k, n in target.items() if n != 1} | (refs - set(target))
    if kind == "citations":
        bad |= set(target) - refs
    if bad or not refs:
        raise ValueError((kind, bad))
    print(len(target), kind, "OK")


keys("labels", r"\\label\{([^{}]+)\}", r"\\(?:eq|page|auto)?ref\{([^{}]+)\}")
keys(
    "citations",
    r"\\bibitem(?:\[[^]]*\])?\{([^{}]+)\}",
    r"\\cite(?:\[[^]]*\])?\{([^{}]+)\}",
)
for link in re.findall(r"\]\(([^)#]+)(?:#[^)]*)?\)", (root / "README.md").read_text()):
    if "://" not in link and not (root / link).exists():
        raise ValueError(f"broken link {link}")
