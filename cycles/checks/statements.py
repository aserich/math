"""Check printed source headers, relative README links and declaration anchors."""
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
index = {name: (path, int(a), int(b))
         for name, path, a, b in (line.split("\t") for line in
         (root/"lean/INDEX.tsv").read_text(encoding="utf-8").splitlines()[1:])}


def require(ok, what):
    if not ok:
        raise SystemExit(what)


paper = (root/"tex/formal.tex").read_text(encoding="utf-8")
pattern = r"\\texttt\{([A-Za-z.\\_]+)\}\}\s*\\begin\{Verbatim\}\[.*?\]\n(.*?)\n\\end\{Verbatim\}"
printed = re.findall(pattern, paper, re.S)
require(len(printed) == 17 == paper.count(r"\begin{Verbatim}"), "Header count changed")
seen = set()
for label, signature in printed:
    name = "Cycles." + label.replace(r"\_", "_")
    require(name not in seen, f"Repeated header {name}")
    seen.add(name)
    path, a, b = index[name]
    code = (root/"lean"/path).read_text(encoding="utf-8").splitlines()
    declaration = "\n".join(code[a-1:b])
    actual = re.search(r"^theorem .*?(?= :=)", declaration, re.M | re.S)
    require(actual and actual.group() == signature, f"Statement mismatch for {name}")
print(f"{len(printed)} printed Lean headers match their indexed declarations")

readme = (root/"README.md").read_text(encoding="utf-8")
links = anchors = 0
for target in re.findall(r"\]\(([^)]+)\)", readme):
    if ":" in target:
        continue
    relpath, _, frag = target.partition("#")
    path = root/relpath
    require(path.is_file(), f"Missing file {relpath}")
    links += 1
    if frag.startswith("L"):
        code = path.read_text(encoding="utf-8").splitlines()
        line = code[int(frag[1:])-1]
        require(line.startswith(("def ", "theorem ", "lemma ", "abbrev ")), f"Bad anchor {target}")
        anchors += 1
print(f"{links} local links resolve, {anchors} line anchors hit declarations")
