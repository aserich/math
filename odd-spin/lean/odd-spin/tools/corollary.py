#!/usr/bin/env python3
"""Read the 3.1.0 export of Corollary 1.1 and locate its dependencies.

This is an inspection aid. The three proof checkers read the original
NDJSON independently of this script.
"""
import json
import sys

ROOT = "OddSpin.Statement.corollary_one_one"
PART_I = "OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement."
CHECKPOINTS = (
    PART_I + "signed_formula",
    PART_I + "Stationary.stationary_formula",
    "OddSpin.Link.actual_pressure",
    "OddSpin.Link.physical_equilibrium",
    "OddSpin.Tree.compress",
    "OddSpin.Layer.domain_compact",
    "OddSpin.Layer.thermal_limit",
    "OddSpin.Layer.uniform_hessian",
    "OddSpin.Heat.find_reference",
    "OddSpin.Heat.Reference.no_plateau",
    "OddSpin.Moment.projection_and_moments",
    "OddSpin.Layer.project_one",
    "OddSpin.Statement.exact_one_step",
    "OddSpin.OneStep.separation",
    "OddSpin.Literal.conditional_separation",
    "OddSpin.Literal.unrestricted_finite",
    "OddSpin.Literal.mesh_identity",
    "OddSpin.Statement.unrestricted_is_least",
    ROOT,
)


def inspect(path):
    names = {0: ""}
    axioms = set()
    theorems = set()
    last = None
    with open(path, "rb") as stream:
        version = json.loads(next(stream))["meta"]["format"]["version"]
        if version != "3.1.0":
            raise ValueError(f"unknown export format {version}")
        for line in stream:
            # Skip expressions. The exporter writes each record on one line.
            if line.startswith(b'{"in":'):
                node = json.loads(line)
                data = node.get("str", node.get("num"))
                parent = names[data["pre"]]
                component = str(data.get("str", data.get("i")))
                names[node["in"]] = f"{parent}.{component}" if parent else component
            elif line.startswith(b'{"axiom":'):
                axioms.add(names[json.loads(line)["axiom"]["name"]])
            elif line.startswith(b'{"thm":'):
                last = names[json.loads(line)["thm"]["name"]]
                theorems.add(last)

    if last != ROOT:
        raise ValueError(f"unexpected last theorem {last}")
    if axioms != {"propext", "Quot.sound", "Classical.choice"}:
        raise ValueError(f"unexpected axiom list {sorted(axioms)}")
    missing = set(CHECKPOINTS) - theorems
    if missing:
        raise ValueError(f"missing proof steps {sorted(missing)}")
    print("Axioms in export:", ", ".join(sorted(axioms)))
    print("Theorems present in this single-root export:")
    for name in CHECKPOINTS:
        print("  " + name)


if __name__ == "__main__":
    inspect(sys.argv[1])
