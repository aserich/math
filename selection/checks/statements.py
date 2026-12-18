"""Check Appendix C verbatim excerpts, the replay record and local README links.

Run with Python 3.10+ from any directory. This is a source comparison,
independent of the proof checkers in lean/verify.sh.
"""
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
# Include the original section variable commands where the statement
# uses them. Unused variables in such a command are not theorem arguments.
HEADERS = {
    "Selection.Statement.conditional_selection": ("X Q",),
    "Sparse.Counts.information_limit": ("Q",),
    "Sparse.Edges.bernoulli_sbm": ("Q",),
    "Sparse.SBM.threshold": (),
    "Sparse.SBM.success": ("Q",),
    "Sparse.SBM.above_onset": (),
    "Sparse.Potts.component_entropy": (),
    "Selection.Dilute.interval": (),
    "Selection.Dilute.sharp_witness": (),
    "Selection.Statement.selection": ("X Q",),
    "Sparse.Side.borel": ("Q",),
    "Sparse.Side.marked_limit": (),
    "Selection.Optimizers.Statement.all_probes": ("Q",),
    "Selection.Optimizers.Statement.uniqueness": (),
    "Selection.Extremes.Statement.neither": (),
    "Sparse.Binary.enriched_limit": (),
}


def read(path):
    return path.read_text(encoding="utf-8")


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def excerpt(name, record):
    path, first, last = record
    lines = read(LEAN / path).splitlines()
    pieces = []
    for variables in HEADERS[name]:
        start = "variable {" + variables + " : Type}"
        rows = [i for i in range(first - 1) if lines[i].startswith(start)]
        require(len(rows) == 1, f"Missing or ambiguous section variables for {name}")
        i = rows[0]
        pieces.append(lines[i])
        while lines[i + 1].startswith(" "):
            i += 1
            pieces.append(lines[i])
    declaration = "\n".join(lines[first - 1:last])
    # Stop at the proof, preserving the local let-bindings in uniqueness.
    pattern = r"^theorem " + re.escape(name.rsplit(".", 1)[1]) + r"\b.*?(?= := by\b)"
    header = re.search(pattern, declaration, flags=re.M | re.S)
    require(header, f"No theorem header at {path}:{first} for {name}")
    return "\n".join(pieces + [header.group()])


def check_paper(index):
    tex = read(ROOT / "tex/certificate.tex")
    pattern = (
        r"\\lean\{([\w.]+)\}\}\s*\\begin\{Verbatim\}\[[^\n]*\]\n"
        r"(.*?)\n\\end\{Verbatim\}"
    )
    printed = re.findall(pattern, tex, flags=re.S)
    require(len(printed) == len(HEADERS) == tex.count(r"\begin{Verbatim}"),
            "Unexpected number of printed Lean statements")
    require({name for name, _ in printed} == set(HEADERS), "Statement set changed")
    for name, text in printed:
        require(text == excerpt(name, index[name]), f"Source mismatch for {name}")
    print(f"{len(printed)} theorem headers and their section variables match Lean")
    log = read(ROOT / "VERIFICATION.txt")
    revision = re.search(r"^Lean \(version ([^,]+), .*?commit ([0-9a-f]{40}),", log)
    require(revision and "Lean " + revision[1] in tex and revision[2] in tex,
            "Lean revision mismatch")
    manifest = json.loads(read(LEAN / "lake-manifest.json"))
    mathlib = next(item for item in manifest["packages"] if item["name"] == "mathlib")
    require(mathlib["rev"] in tex, "Mathlib revision mismatch")
    axioms = re.search(r"^Exported axioms (.+)$", log, re.M)
    require(axioms and set(axioms[1].split(", ")) == {"Classical.choice", "Quot.sound", "propext"}
            and all(r"\lean{" + name + "}" in tex for name in axioms[1].split(", ")),
            "Axiom list mismatch")
    roots = re.findall(r"^(\S+) uses \[", log, re.M)
    require(roots == list(index) and len(roots) == 1034, "Replay root list mismatch")
    digest = re.search(r"^Export SHA-256 ([0-9a-f]{64})$", log, re.M)
    require(digest and digest[1] in tex, "Export digest mismatch")
    require("checked 50825 declarations" in log and "50,825" in tex and "1,034" in tex,
            "Replay counts changed")
    require(all(line in log.splitlines() for line in [
        "Theorem roots passed", f"Matched {len(roots)} theorem records with proof terms",
        "Lean kernel replay passed", "Lean4Lean replay passed", "Nanoda replay passed",
    ]), "Missing kernel or export confirmation")
    for name in ("Sparse.SBM.above_onset", "Sparse.Potts.component_entropy"):
        require(excerpt(name, index[name]) in read(ROOT / "README.md"),
                f"README header drift for {name}")
    print(f"{len(roots)} indexed roots and the printed export digest match the log")


def check_links(index):
    links = anchors = 0
    for label, target in re.findall(r"\[([^\]\n]+)\]\(([^)]+)\)", read(ROOT / "README.md")):
        if ":" in target:
            continue
        path, _, fragment = target.partition("#")
        if not path:
            continue
        require((ROOT / path).exists(), f"Broken README link {target}")
        links += 1
        if fragment.startswith("L"):
            line = int(fragment[1:].split("-")[0])
            require(1 <= line <= len(read(ROOT / path).splitlines()), f"Bad line {target}")
            declaration = read(ROOT / path).splitlines()[line-1].strip()
            require(re.match(r"^(?:@\[.*?\] )?(?:theorem|lemma|def|abbrev) ", declaration),
                    f"Anchor misses declaration {target}")
            name = label.strip("`")
            if name in index:
                source, first, _ = index[name]
                rows = read(LEAN / source).splitlines()
                while rows[first-1].startswith("/--"):
                    while "-/" not in rows[first-1]:
                        first += 1
                    first += 1
                require((path, line) == ("lean/" + source, first), f"Wrong source for {name}")
            anchors += 1
    print(f"{links} local README links resolve, including {anchors} line anchors")


if __name__ == "__main__":
    records = read(LEAN / "INDEX.tsv").splitlines()[1:]
    index = {name: (path, int(first), int(last)) for name, path, first, last
             in (line.split("\t") for line in records)}
    require(len(index) == len(records), "Duplicate index entries")
    check_paper(index)
    check_links(index)
