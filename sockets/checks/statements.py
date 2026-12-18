"""Check Appendix A against Lean sources and the archived audit, without running Lean."""
from pathlib import Path
import csv
import json
import re

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"

# Each pair selects complete section-variable commands in the indexed module.
# Lean includes only parameters used by the theorem. Closed statements need none.
CONTEXT = {
    "Sockets.Statement.Typed.conditional_selection": [(11, 13)],
    "Sockets.Statement.Typed.random_lift": [(9, 11)],
    "Sockets.Protograph.parity_selection": [(9, 9)],
    "Codes.Density.Xor.half_bit": [],
    "Codes.Density.Xor.six_ports": [],
    "Codes.Compare.all_channels": [(7, 8), (31, 31), (35, 40)],
    "Codes.Compare.simple_channels": [(6, 7), (10, 16)],
    "Codes.MET.protograph": [(8, 8), (10, 10), (48, 49)],
    "Codes.MET.simple_protograph": [(7, 7), (9, 11)],
    "Codes.MET.one_pool": [(8, 8), (10, 10)],
    "Codes.BEC.AR4JA.bracket": [],
    "Codes.BEC.AR4JA.limits": [],
    "Profiles.Statement.profiles": [(11, 11)],
    "Profiles.Observed.from_counts": [(10, 14)],
}


def read(path):
    return path.read_text(encoding="utf-8")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def excerpt(name, row):
    lines = read(LEAN / row["source"]).splitlines()
    start, end = int(row["first_line"]), int(row["last_line"])
    decl = "\n".join(lines[start - 1:end])
    pattern = r"^theorem " + re.escape(name.split(".")[-1]) + r"\b.*?(?=\s+:=(?: by\b| *\n|$))"
    header = re.search(pattern, decl, re.M | re.S)
    require(header, f"Missing declaration or proof boundary for {name}")
    context = ["\n".join(lines[a - 1:b]) for a, b in CONTEXT[name]]
    return "\n".join(context + [header[0]])


def main():
    tex = read(ROOT / "tex/certificate.tex")
    log = read(ROOT / "VERIFICATION.txt")
    rows = list(csv.DictReader(read(LEAN / "INDEX.tsv").splitlines(), delimiter="\t"))
    index = {row["declaration"]: row for row in rows}
    roots = re.findall(r"^  ``([^,\s]+),?$", read(LEAN / "Audit.lean"), re.M)
    require(len(rows) == len(index) == 1552 and roots == list(index), "Audit/index mismatch")
    uses = re.findall(r"^(\S+) uses \[(.*?)\]$", log, re.M)
    require([key for key, _ in uses] == roots, "Recorded root list differs from Audit.lean")
    blocks = re.findall(
        r"^% source ([\w.]+)\n\\begin\{verbatim\}\n(.*?)\n\\end\{verbatim\}",
        tex, re.M | re.S,
    )
    require(len(blocks) == tex.count(r"\begin{verbatim}") == 14, "Expected 14 excerpts")
    require(set(name for name, _ in blocks) == set(CONTEXT), "Incorrect set of declarations")
    for name, printed in blocks:
        require(excerpt(name, index[name]).split() == printed.split(), f"Mismatch at {name}")
        require(r"\nolinkurl{" + name + "}" in tex, f"Missing printed name {name}")

    def capture(pattern):
        found = re.findall(pattern, log, re.M)
        require(len(found) == 1, f"Expected a single match for {pattern}")
        return found[0]

    version, commit = capture(r"^Lean \(version ([\d.]+), .*commit ([a-f0-9]{40}),")
    require(read(LEAN / "lean-toolchain").strip() == "leanprover/lean4:v" + version, "Lean pin")
    packages = json.loads(read(LEAN / "lake-manifest.json"))["packages"]
    mathlib = next(p["rev"] for p in packages if p["name"] == "mathlib")
    digest = capture(r"^Export SHA-256 ([0-9a-f]{64})$")
    total = capture(r"^checked (\d+) declarations$")
    require(capture(r"^Matched (\d+) theorem records with proof terms$") == str(len(roots)),
            "Incorrect proof count")
    for value in (commit, mathlib, digest, "Lean~" + version, f"{len(roots)} theorem roots",
                  f"{total} declarations"):
        require(value in tex, f"Missing or changed metadata {value}")
    axioms = {"propext", "Classical.choice", "Quot.sound"}
    require(set(capture(r"^Exported axioms (.*)$").split(", ")) == axioms, "Export axioms")
    require(all(set(a.split(", ")) <= axioms for _, a in uses if a), "Unexpected root axiom")
    for axiom in axioms:
        require(r"\texttt{" + axiom + "}" in tex, f"Missing axiom {axiom}")
    for checker in ("Lean kernel", "Lean4Lean", "Nanoda"):
        require(checker + " replay passed" in log, f"Missing replay for {checker}")
    print(f"{len(blocks)} theorem statements and section parameters match the Lean sources.")
    print(f"Recorded export matches Appendix A: {len(roots)} roots, {total} declarations.")
    print("Export SHA-256", digest)


if __name__ == "__main__":
    main()
