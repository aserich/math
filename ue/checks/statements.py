"""Generate or check the keyed Lean excerpts and README source links."""
import argparse
import csv
import json
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
NAMES = """
UE.Partial.threshold
UE.Partial.uniform_threshold
UE.Statement.universal
UE.Partial.lower_all
UE.Partial.upper_all
UE.Statement.connamacher_molloy
UE.Statement.agreement
UE.limiting_excess
UE.backbone_limit
UE.type_bound
UE.internal_bound
UE.Parity.sharpness
UE.Cycle.exceptions_needed
""".split()
CANONICAL = "UE.Repair.canonical_limit"


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def read(path):
    return path.read_text(encoding="utf-8")


def load_index():
    with (LEAN / "INDEX.tsv").open(encoding="utf-8", newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    index = {r["declaration"]: (r["source"], int(r["first_line"]), int(r["last_line"]))
             for r in rows}
    roots = re.findall(r"^  \x60\x60([^,\s]+),?$", read(LEAN / "Audit.lean"), re.M)
    require(len(index) == len(rows) and roots == list(index), "Audit roots and INDEX.tsv disagree")
    return index


def metadata(index):
    log = read(ROOT / "VERIFICATION.txt")
    uses = re.findall(r"^(\S+) uses \[([^\]]*)\]$", log, re.M)
    require([name for name, _ in uses] == list(index), "Recorded roots differ from INDEX.tsv")
    axioms = {a for _, deps in uses for a in deps.split(", ") if a}
    require(axioms == {"propext", "Classical.choice", "Quot.sound"}, "Unexpected axiom set")
    require(f"Matched {len(index)} theorem records with proof terms" in log,
            "Missing proof-term count")
    for checker in ("Lean kernel", "Lean4Lean", "Nanoda"):
        require(checker + " replay passed" in log, "Missing replay for " + checker)

    def capture(pattern):
        m = re.search(pattern, log, re.M)
        require(m, "Missing verification detail " + pattern)
        return m[1]

    version = capture(r"^Export format [\d.]+ using Lean ([\d.]+)$")
    checked = capture(r"^checked (\d+) declarations$")
    digest = capture(r"^Export SHA-256 ([0-9a-f]{64})$")
    source = read(ROOT / "tex/ue.tex")
    commit = capture(r"^Lean \(version [^,]+, [^,]+, commit ([a-f0-9]{40}),")
    packages = json.loads(read(LEAN / "lake-manifest.json"))["packages"]
    mathlib, = [pkg["rev"] for pkg in packages if pkg["name"] == "mathlib"]
    for field in (commit, mathlib, digest, f"Lean {version}", f"{len(index)} theorem roots",
                  f"{int(checked):,} declarations"):
        require(field in source, f"Verification metadata missing from paper: {field}")
    require(read(LEAN / "lean-toolchain").strip().endswith(":v" + version), "Wrong Lean version")
    table = source.split(r"\begin{longtable}", 1)[1].split(r"\end{longtable}", 1)[0]
    for label in re.findall(r"\\label\{(thm:[^}]+)\}", source):
        require(r"\ref{" + label + "}" in table, f"Missing correspondence for {label}")
    for name in re.findall(r"\\lean\{([^}]+)\}", table):
        require("UE." + name in index, f"Unindexed table entry {name}")
    require(r"\input{signatures}" in source, "Signature appendix is not included")
    return (f"% Lean {version}, {len(index)} audited roots, {checked} declarations checked by Lean4Lean\n"
            f"% Export SHA-256 {digest}\n")


def theorem(name, index):
    file, first, last = index[name]
    lines = read(LEAN / file).splitlines()
    for i in range(first - 1, last):
        m = re.match(r"^(?:@\[.+?\] )?(?:theorem|lemma) +(\S+)", lines[i])
        if m:
            require(name.endswith("." + m[1]), "Wrong indexed theorem for " + name)
            return file, i + 1, lines[i:last]
    raise SystemExit("Cannot find theorem " + name)


def signature(name, index):
    file, start, lines = theorem(name, index)
    # The selected proofs all begin at an end-of-line := or := by.
    # Preserve the two local let bindings in internal_bound.
    for i, line in enumerate(lines):
        end = re.search(r"\s+:=(?: by)?\s*$", line)
        if end:
            excerpt = lines[:i] + [line[:end.start()]]
            return file, start, excerpt
    raise SystemExit("Cannot find proof boundary for " + name)


DEFINITIONS = [
    ("UE.Complete", "Complete"),
    ("UE.Rules", "Rules"),
    ("UE.Single", "Slot"),
    ("UE.Partial.Rules", "PartialModel"),
    ("UE.Partial.forget", "PartialModel"),
    ("UE.Sampling", "SamplingMode"),
    ("UE.slots", "SamplingMode"),
    ("UE.Partial.law", "PartialModel"),
    ("UE.Partial.allOrders", "MarkedGraph"),
    ("UE.Partial.models", "AllModels"),
    ("UE.Statement.Instance", "Statement"),
    ("UE.Statement.solutions", "Statement"),
    ("UE.Statement.probability", "Statement"),
    ("UE.Statement.averageTV", "Statement"),
]


def definition(file, name):
    lines = read(LEAN / file).splitlines()
    matches = [i for i, text in enumerate(lines) if re.match(r"^(?:def|structure|inductive|abbrev) " + re.escape(name) + r"(?:\s|$)", text)]
    require(len(matches) == 1, "Cannot identify definition " + name)
    i, = matches
    end = lines.index("", i)
    return file, i + 1, lines[i:end]


def anchors(readme, index):
    def fix(m):
        label, name, file = m.groups()
        if name in index:
            file, line, _ = theorem(name, index)
        else:
            local = name.split(".")[-1]
            pattern = r"^(?:def|abbrev|structure|inductive) " + re.escape(local) + r"\b"
            lines = read(LEAN / file).splitlines()
            found = [i for i, text in enumerate(lines, 1) if re.search(pattern, text)]
            require(len(found) == 1, "Cannot identify README source link for " + name)
            line, = found
        return f"[{label}](lean/{file}#L{line})"

    pattern = r"\[(\x60([^\x60]+)\x60[^\]]*)\]\(lean/([^)]+\.lean)#L\d+\)"
    result, count = re.subn(pattern, fix, readme)
    require(count and count == readme.count(".lean#L"), "Unrecognized Lean line link")
    return result, count


MATH = {
    "⟨": r"\langle", "⟩": r"\rangle", "×": r"\times", "∘": r"\circ",
    "⁻": r"{}^{-}", "¹": r"{}^{1}", "⇒": r"\Rightarrow",
    "∏": r"\prod", "¬": r"\neg", "δ": r"\delta", "ε": r"\varepsilon", "η": r"\eta",
    "θ": r"\theta", "ᶠ": r"{}^{\mathrm{f}}", "ℕ": r"\mathbb{N}",
    "ℝ": r"\mathbb{R}", "→": r"\to", "∀": r"\forall", "∃": r"\exists",
    "∈": r"\in", "∉": r"\notin", "∑": r"\sum", "∧": r"\wedge",
    "≤": r"\le", "𝓝": r"\mathcal{N}", "≠": r"\ne", "∨": r"\vee",
    "↔": r"\leftrightarrow", "∅": r"\emptyset", "≥": r"\ge",
}
SPECIAL = {"_": r"\_", "{": r"\{", "}": r"\}", "^": r"\textasciicircum{}",
           "\\": r"\textbackslash{}", "%": r"\%", "#": r"\#", "&": r"\&",
           "$": r"\$", "~": r"\textasciitilde{}"}


def escape(line):
    text = ""
    for c in line:
        if c in MATH:
            text += "$" + MATH[c] + "$"
        elif c.isascii():
            text += SPECIAL.get(c, c)
        else:
            raise SystemExit(f"Add a LaTeX mapping for {c}")
    return text


def typeset(line):
    text = escape(line)
    indent = len(text) - len(text.lstrip())
    return r"\hbox{" + r"\ " * indent + text.lstrip() + "}"


def wrap(line):
    while len(line) > 86:
        # Prefer a complete binder, falling back to an existing space.
        k = line.rfind(" (", 42, 87)
        if k < 0:
            k = line.rfind(" ", 40, 87)
        require(k > 0, "No available line break in " + line)
        yield line[:k]
        line = "    " + line[k+1:]
    yield line


def block(name, source):
    file, start, lines = source
    end = start + len(lines) - 1
    code = "\n".join(typeset(part) for line in lines for part in wrap(line))
    return rf"""
\par\medskip\noindent
\begin{{minipage}}{{\linewidth}}
\linespread{{1}}\normalfont\fontsize{{9}}{{11}}\selectfont
\textcolor{{ink}}{{\texttt{{{escape(name)}}}}}\hfill
{{\fontsize{{8}}{{10}}\selectfont\texttt{{{file}}}, lines {start}--{end}}}\par
\vskip 2pt
\ttfamily\fontsize{{8.5}}{{10.25}}\selectfont
{code}
\end{{minipage}}\par
"""


def check_readme_excerpts(readme):
    # The README may omit these examples. Where present, each paragraph
    # must occur verbatim and in order within the signature's source file.
    for block in re.findall(r"\x60{3}lean\n(.*?)\n\x60{3}", readme, re.S):
        if "theorem universal " in block:
            source = read(LEAN / "UE/Statement.lean")
        elif "theorem connamacher_molloy " in block:
            source = read(LEAN / "UE/SimpleStatement.lean")
        else:
            continue
        end = 0
        for part in block.split("\n\n"):
            start = source.find(part, end)
            require(start >= 0, "Stale README excerpt near " + part[:50])
            end = start + len(part)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate excerpts and source links")
    args = parser.parse_args()
    index = load_index()
    text = "% Generated by checks/statements.py from the indexed Lean sources.\n" + metadata(index)
    for full, module in DEFINITIONS:
        text += block(full, definition("UE/" + module + ".lean", full.split(".")[-1]))
    names = NAMES.copy()
    if CANONICAL in index:
        names.insert(names.index("UE.Parity.sharpness"), CANONICAL)
    for name in names:
        if name == CANONICAL:
            text += block("UE.Fibre.Result", definition("UE/FibreLimit.lean", "Result"))
        text += block(name, signature(name, index))
    md = ROOT / "README.md"
    updated, count = anchors(read(md), index)
    check_readme_excerpts(updated)
    for path, content in ((ROOT / "tex/signatures.tex", text), (md, updated)):
        if not path.exists() or read(path) != content:
            require(args.write, f"Stale {path.name}. Run python3 -B checks/statements.py --write")
            path.write_text(content, encoding="utf-8")
    print(f"Checked {len(names)} theorem signatures, {len(DEFINITIONS) + 1} definitions, {count} README line links and the replay record")


if __name__ == "__main__":
    main()
