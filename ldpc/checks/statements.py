"""Check the printed declarations against the pinned source and replay log."""

from pathlib import Path
import csv
import re
import json

root = Path(__file__).resolve().parents[1]
lean = root / "lean"
index = {
    x["declaration"]: x
    for x in csv.DictReader(
        (lean / "INDEX.tsv").read_text().splitlines(), delimiter="\t"
    )
}
defs = {
    "Codes.Coding.design": "Coding.lean",
    "Sockets.Profile.step": "Sockets/Profile.lean",
    "OnePool.codeEntropy": "OnePool/Kernel.lean",
    "OnePool.functional": "OnePool/Charge.lean",
    "Codes.Density.Stability.Coupled.UniqueBelow": "OnePool/CoupledDecoder.lean",
    "Codes.Density.Stability.Coupled.KYMP47": "OnePool/PotentialThreshold.lean",
    "Codes.Density.Family": "OnePool/FullThreshold.lean",
    "Codes.Density.Growth": "OnePool/FiniteProfiles.lean",
}


def source(name):
    key = name.split(".")[-1]
    if name in defs:
        text = (lean / defs[name]).read_text()
        return re.search(
            r"^(?:def|structure) " + key + r" .*?(?=\n\n)", text, re.M | re.S
        )[0]
    row = index[name]
    lines = (lean / row["source"]).read_text().splitlines()
    text = "\n".join(lines[int(row["first_line"]) - 1 : int(row["last_line"])])
    return re.search(
        r"^theorem " + re.escape(key) + r"\b.*?(?=\s+:=(?: by\b| *\n|$))",
        text,
        re.M | re.S,
    )[0]


def check():
    tex = (root / "tex/certificate.tex").read_text()
    log = (root / "VERIFICATION.txt").read_text()
    blocks = re.findall(
        r"^% source ([\w.]+)\n\\begin\{verbatim\}\n(.*?)\n\\end\{verbatim\}",
        tex,
        re.S | re.M,
    )
    assert len(blocks) == tex.count(r"\begin{verbatim}") == 21
    assert len(set(n for n, _ in blocks)) == len(blocks)
    for name, printed in blocks:
        assert source(name).split() == printed.split(), name
        if name in index:
            assert name in log, name
    digest = re.search("Export SHA-256 ([0-9a-f]{64})", log)[1]
    assert digest in tex
    assert str(len(index)) in tex and "Matched %s theorem records" % len(index) in log
    assert re.search(r"checked (\d+) declarations", log)[1] in tex
    assert re.search(r"commit ([0-9a-f]{40})", log)[1] in tex
    pkgs = json.loads((lean / "lake-manifest.json").read_text())["packages"]
    assert next(p["rev"] for p in pkgs if p["name"] == "mathlib") in tex
    for tool in ("Lean kernel", "Lean4Lean", "Nanoda"):
        assert tool + " replay passed" in log
    assert "Exported axioms Classical.choice, Quot.sound, propext" in log
    print(
        f"{len(blocks)} Lean excerpts agree with source. Replay metadata and digest match."
    )


if __name__ == "__main__":
    check()
