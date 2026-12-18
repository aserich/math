"""Check the TeX labels, reference types and bibliography against the final aux."""
from collections import Counter
from pathlib import Path
import re
import sys


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def check(aux):
    root = Path(__file__).resolve().parents[1] / "tex"
    files = sorted(root.glob("*.tex"))
    src = "\n".join(p.read_text(encoding="utf-8") for p in files)
    src = re.sub(r"(?<!\\)%[^\n]*", "", src)
    inputs = set(re.findall(r"\\input\{([^}]+)\}", src))
    require(inputs == {p.stem for p in files} - {"sockets"}, "TeX input list mismatch")
    labels = re.findall(r"\\label\{([^}]+)\}", src)
    refs = re.findall(r"\\(eqref|ref)\{([^}]+)\}", src)
    src = src.replace(r"\leavevmode", "")
    require(len(labels) == len(set(labels)), "Repeated source label")
    used = {name for _, name in refs}
    require(used <= set(labels), f"Missing labels {used - set(labels)}")
    records = re.findall(
        r"^\\newlabel\{([^}]+)\}\{\{([^}]*)\}\{(\d+)\}\{.*\}\{([^}]+)\}\{.*\}\}$",
        aux, re.M)
    dest = {name: (number, int(page), target)
            for name, number, page, target in records if name in labels}
    require(set(dest) == set(labels), f"Missing aux targets {used - set(dest)}")
    require(len({v[2] for v in dest.values()}) == len(labels), "Duplicate hyperlink target")
    types = {"lem": {"lemma"}, "prop": {"proposition"}, "eq": {"equation"}, "thm": {"theorem", "lemma", "corollary", "proposition"},
             "app": {"appendix"}, "cor": {"corollary"}, "sec": {"section", "subsection"}}
    for command, name in refs:
        number, page, target = dest[name]
        kind = target.split(".")[0]
        require(number and page and kind in types[name.split(":")[0]],
                f"Wrong target type for {name}")
        require((command == "eqref") == (kind == "equation"),
                f"Wrong reference command for {name}")
    headings = re.findall(
        r"\\begin\{(theorem|lemma|corollary|proposition)\}"
        r"(?:\[[^\]]+\])?\s*\\label\{([^}]+)\}", src)
    for kind, name in headings:
        require(dest[name][2].split(".")[0] == kind, f"Bad theorem type for {name}")
    numbers = [dest[name][0] for kind, name in headings]
    require(list(map(int, numbers)) == list(range(1, 25)), "Expected results 1 through 24")

    bib = re.findall(r"\\bibitem\{([^}]+)\}", src)
    entries = re.findall(r"\\bibcite\{([^}]+)\}\{\d+\}", aux)
    cites = [k.strip() for chunk in re.findall(r"\\cite(?:\[[^\]]+\])?\{([^}]+)\}", src)
             for k in chunk.split(",")]
    actual = re.findall(r"\\citation\{([^}]+)\}", aux)
    require(len(bib) == len(set(bib)) and bib == entries, "Bibliography list mismatch")
    require(set(bib) == set(cites) and Counter(cites) == Counter(actual),
            "Missing, unused, or unresolved citation")
    eq_count = sum(x == "eqref" for x, _ in refs)
    print(f"Verified {len(labels)} labels, {len(refs)} cross-references "
          f"({eq_count} to equations), {len(entries)} cited bibliography entries.")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Use ./build.sh from the archive root.")
    check(Path(sys.argv[1]).read_text(encoding="utf-8"))
