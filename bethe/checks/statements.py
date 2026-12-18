"""Validate source headers independently of the PDF build, and README anchors."""

from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
INDEX = {
    name: (path, int(a), int(b))
    for name, path, a, b in (
        line.split("\t")
        for line in (ROOT / "lean/INDEX.tsv")
        .read_text(encoding="utf-8")
        .splitlines()[1:]
    )
}
HEADERS = """Paper.finite_graph Paper.maximizer Paper.limits Paper.uniqueness
Paper.order_identity Net.Bond.Direct.finite_order Tree.SeedSystem.seed_lemma
Tree.Solves.nonnegative Tree.Solves.ordered Tree.Markov.optimizing_chain
Paper.finite_upper Paper.separator Paper.prescribed Paper.isolated
Paper.percolation Paper.threshold Paper.free_wired Paper.forest Paper.girth
Cube.association Cube.ruozzi Graph.cover_upper
Paper.rates Paper.rates_girth Paper.potts_finite Paper.potts_tree""".split()


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def source(name):
    path, first, last = INDEX["Bethe." + name]
    lines = (ROOT / "lean" / path).read_text(encoding="utf-8").splitlines()
    start = next(i for i in range(first - 1, last) if lines[i].startswith("theorem "))
    # Local let-bindings in the statement have their own :=. The proof
    # separator always ends the declaration line or introduces a by block.
    text = "\n".join(lines[start:last])
    match = re.search(r" :=(?= by\b|\n|$)", text)
    require(match, "No proof separator for " + name)
    return text[: match.start()]


def main():
    tex = (ROOT / "tex/btformal.tex").read_text(encoding="utf-8")
    pattern = (
        r"\\lean\{([\w.]+)\}\}\s*\\begin\{Verbatim\}\[.*?\]\n(.*?)\n\\end\{Verbatim\}"
    )
    printed = re.findall(pattern, tex, re.S)
    require(
        len(printed) == len(HEADERS) == tex.count(r"\begin{Verbatim}"),
        "Source header count mismatch",
    )
    require({name for name, _ in printed} == set(HEADERS), "Header set mismatch")
    for name, header in printed:
        require(header == source(name), "Source header changed for " + name)
    print(f"{len(printed)} printed Lean headers match the declaration sources")
    links = anchors = 0
    for target in re.findall(
        r"\]\(([^)]+)\)", (ROOT / "README.md").read_text(encoding="utf-8")
    ):
        if ":" in target:
            continue
        path, _, fragment = target.partition("#")
        require((ROOT / path).is_file(), f"Broken file link {target}")
        links += 1
        if fragment.startswith("L"):
            lines = (ROOT / path).read_text(encoding="utf-8").splitlines()
            require(
                lines[int(fragment[1:]) - 1].startswith(
                    ("theorem ", "lemma ", "def ", "abbrev ")
                ),
                f"Anchor misses declaration {target}",
            )
            anchors += 1
    print(f"{links} README paths exist, {anchors} anchors land on declarations")


if __name__ == "__main__":
    main()
