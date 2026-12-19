#!/usr/bin/env python3
"""Build all local modules from source. Inspect every local declaration.

Run python3 checks/formal.py --replay --reports verification
Pass --packages /PATH/TO/.lake/packages to reuse a matching Mathlib build.
No module is written into the dependency tree. Replays use the three
checkers distributed with the pinned Lean toolchain.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PROJECT = ROOT / "lean"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def checked(cmd, env=None, source=None):
    p = subprocess.run(cmd, cwd=PROJECT, env=env, encoding="utf-8", input=source,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode:
        raise SystemExit(p.stdout + f"\nFailed with status {p.returncode}")
    return p.stdout


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def dependencies(args):
    toolchain = (PROJECT / "lean-toolchain").read_text().strip()
    path = Path.home() / ".elan" / "toolchains" / toolchain.replace("/", "--").replace(":", "---")
    lean = args.lean or (str(path / "bin" / "lean") if path.is_dir() else shutil.which("lean"))
    if not lean:
        raise SystemExit("Install the toolchain named in lean/lean-toolchain or pass --lean.")
    version = checked([lean, "--version"]).strip()
    print(version, flush=True)
    if not re.search(r'version 4\.36\.0,', version):
        raise SystemExit("Wrong toolchain.")
    prefix = Path(checked([lean, "--print-prefix"]).strip())
    data = json.loads((PROJECT / "lake-manifest.json").read_text())
    packages = args.packages.resolve()
    if not (packages / "mathlib" / ".lake/build/lib/lean/Mathlib").is_dir():
        raise SystemExit("Mathlib cache not found. See README.md for Lake setup or --packages.")
    lib = []
    for package in data["packages"]:
        loc = packages / package["name"]
        lib.append(loc / ".lake/build/lib/lean")
        if not (loc / ".git").exists():
            raise SystemExit(f"Cannot verify the Git revision of {package['name']}.")
        git = ["git", "--no-optional-locks", "-C", str(loc)]
        if checked(git + ["rev-parse", "HEAD"]).strip() != package["rev"]:
            raise SystemExit(f"Revision mismatch for {package['name']}.")
        if checked(git + ["status", "--untracked-files=no", "--porcelain"]).strip():
            raise SystemExit(f"Tracked changes in the dependency {package['name']}.")
        print("Revision", package["name"], package["rev"], flush=True)
    return lean, prefix / "bin", [*lib, prefix / "lib/lean"]


def sources():
    files = sorted(PROJECT.glob("Capacity/*.lean")) + [PROJECT / "Capacity.lean",
                                                       PROJECT / "Audit.lean"]
    local = set(PROJECT.glob("*.lean"))
    for directory in PROJECT.iterdir():
        if directory.is_dir() and directory.name != ".lake":
            local.update(directory.rglob("*.lean"))
    if set(files) != local:
        raise SystemExit(f"Unexpected set of Lean files {set(files) ^ local}.")
    modules = {f.relative_to(PROJECT).with_suffix("").as_posix().replace("/", "."): f
               for f in files}
    deps = {}
    for key, f in modules.items():
        src = f.read_text()
        if re.search(r'(?m)\b(sorry|admit|axiom|unsafe|partial\s+def|native_decide|run_tac|run_cmd)\b', src):
            raise SystemExit(f"Review placeholder, axiom, or custom evaluation in {key}.")
        deps[key] = re.findall(r'(?m)^(?:public )?import (Capacity(?:\.\w+)*)\s*$', src)
        if set(deps[key]) - modules.keys():
            raise SystemExit(f"Missing dependency of {key}.")
    seen, todo = set(), ["Audit"]
    while todo:
        key = todo.pop()
        if key not in seen:
            seen.add(key)
            todo.extend(deps[key])
    if seen != set(modules):
        raise SystemExit(f"Unreachable modules {set(modules) - seen}")
    roots = re.findall(r"(?m)^#print axioms (Capacity\.[^\s]+)$", modules["Audit"].read_text())
    if not roots or len(roots) != len(set(roots)):
        raise SystemExit("Missing or repeated audit roots.")
    return modules, deps, roots


def compile_project(lean, env, root, modules, deps, roots):
    pending = set(modules)
    audit = ""
    while pending:
        ready = [key for key in sorted(pending) if pending.isdisjoint(deps[key])]
        if not ready:
            raise SystemExit("Circular local imports.")
        for key in ready:
            f = modules[key].relative_to(PROJECT)
            output = root / f.with_suffix(".olean")
            result = checked([lean, "-j2", "-o", str(output), str(f)], env)
            if "warning:" in result or "error:" in result:
                raise SystemExit(result)
            print("Verified", key, flush=True)
            if key == "Audit":
                audit = result
            pending.remove(key)
    reports = re.findall(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", audit)
    if [name for name, _ in reports] != roots or any(
        set(map(str.strip, group.split(","))) - ALLOWED for _, group in reports
    ):
        raise SystemExit("Unexpected axiom output\n" + audit)
    print(audit, end="")
    print(f"PASS. {len(modules)} modules. {len(roots)} selected axiom reports.", flush=True)


def inventory(raw, modules, roots):
    """Check all theorem and definition entries, including private names."""
    records, used = {}, set()
    compiler = []
    for line in raw.splitlines():
        if line.count("\t") != 3:
            raise SystemExit("Unexpected inventory output\n" + line)
        module, kind, name, axioms = line.split("\t")
        if module not in modules:
            raise SystemExit(f"Unexpected declaration {module} {name}.")
        # Independent imports can request the same automatic congruence
        # or equation lemma. The kernel environment has one such name.
        if name in records:
            if records[name][1:] == (kind, axioms) and name.endswith((".congr_simp", ".eq_1")):
                print("Shared generated lemma", name)
                continue
            raise SystemExit(f"Unexpected duplicate {module} {name}.")
        ax = set(filter(None, axioms.split(",")))
        if ax - ALLOWED:
            raise SystemExit(f"Disallowed axioms for {name} {ax - ALLOWED}.")
        if kind in {"thm", "data"}:
            records[name] = (module, kind, axioms)
            used.update(ax)
        elif (kind == "partial" and name.endswith("._unsafe_rec")) or (
                kind == "compiler" and name.endswith(".ctorIdx._impl")):
            compiler.append(name)
        else:
            raise SystemExit(f"Unexpected local declaration {kind} {name}.")
    missing = set(modules) - {"Audit", "Capacity"} - {m for m, _, _ in records.values()}
    theorems = {n for n, (_, kind, _) in records.items() if kind == "thm"}
    if missing or not set(roots) <= theorems:
        raise SystemExit(f"Missing modules {missing}, missing results {set(roots)-theorems}.")
    print("Nonlogical compiler artifacts omitted", len(compiler), flush=True)
    for name in sorted(compiler):
        print("  ", name)
    print("Logical declarations", len(records), "including theorem declarations", len(theorems))
    print("Axioms in local declaration closure", ", ".join(sorted(used)), flush=True)
    return records


def verify_export(path, records):
    """Confirm that every logical local declaration is in the actual replay file."""
    print("Export size in bytes", path.stat().st_size)
    print("Export SHA-256", digest(path), flush=True)
    names = {0: ""}
    exported, axioms = {}, set()
    markers = tuple(b'{"' + k + b'":' for k in
                    (b"in", b"axiom", b"def", b"opaque", b"thm", b"quot", b"inductive"))
    with path.open("rb") as stream:
        header = json.loads(next(stream))["meta"]
        if header["lean"]["version"] != "4.36.0" or header["format"]["version"] != "3.1.0":
            raise SystemExit("Unexpected Lean export format.")
        for line in stream:
            if not line.startswith(markers):
                continue
            row = json.loads(line)
            if "in" in row:
                part = row.get("str", row.get("num"))
                parent = names[part["pre"]]
                names[row["in"]] = (parent + "." if parent else "") + str(part.get("str", part.get("i")))
                continue
            kind, decl = next(iter(row.items()))
            items = decl["types"] + decl["ctors"] + decl["recs"] if kind == "inductive" else [decl]
            for item in items:
                name = names[item["name"]]
                exported[name] = "thm" if kind == "thm" else "data"
                if kind == "axiom":
                    axioms.add(name)
    if axioms - ALLOWED:
        raise SystemExit(f"Disallowed axioms in export {axioms - ALLOWED}.")
    missing = {n for n, (_, kind, _) in records.items() if exported.get(n) != kind}
    if missing:
        raise SystemExit(f"Missing from export ({len(missing)}) {sorted(missing)[:10]}.")
    print(f"PASS. Export contains all {len(records)} local logical declarations.", flush=True)


def replay(root, env, tools, export):
    config = root / "nanoda.json"
    config.write_text(json.dumps({
        "use_stdin": False, "export_file_path": str(export), "permitted_axioms": sorted(ALLOWED),
        "unpermitted_axiom_hard_error": True, "num_threads": 1, "nat_extension": True,
        "string_extension": True
    }))
    for command in [
        ["leanchecker", "--from-export", export],
        ["lean4lean", "--import", export],
        ["nanoda_bin", config]
    ]:
        name, *options = command
        print("Checking", name, flush=True)
        subprocess.run([tools / name, *options], env=env, cwd=PROJECT, check=True)
        print("PASS", name, flush=True)


def reports(out, lean, env, roots, records):
    out.mkdir(exist_ok=True, parents=True)
    lines = ["module\tkind\tdeclaration\taxioms\n"]
    for name, (m, kind, ax) in sorted(records.items(), key=lambda item: (item[1][0], item[0])):
        lines.append(f"{m}\t{kind}\t{name}\t{ax}\n")
    (out / "declarations.tsv").write_text("".join(lines))
    defs = (
        "FD", "FD.E", "FD.ent", "FD.pay", "Ch", "Ch.pair", "Ch.info", "Ch.residual", "Ch.gain",
        "Ch.capacity", "Net.Payload", "MAC.Input", "MAC.Encoder", "MAC.input", "MAC.physical",
        "MAC.error", "MAC.Transmission", "MAC.Transmission.size", "MAC.Transmission.rate",
        "MAC.Design", "MAC.givenOther", "MAC.givenAll", "MAC.cut", "MAC.Design.rate", "MAC.Shannon",
        "MAC.Approachable", "MAC.CommonSequence", "MAC.Table", "MAC.tables", "MAC.Coupled",
        "MAC.Coupled.tx", "MAC.Coupled.trained", "MAC.Coupled.size", "MAC.Coupled.read",
        "MAC.Coupled.learn", "MAC.Coupled.failure", "MAC.Coupled.Bounds", "MAC.Uniform",
        "MAC.CoupledSequence", "MAC.Transmission.Sends", "MAC.Transmission.Receives",
        "Logic.Source", "Logic.Program", "Logic.Program.run", "Logic.Circuit", "Logic.Circuit.eval",
        "DMC.alone", "DMC.family", "DMC.oneSender", "Layout", "Layout.n", "Layout.D", "Layout.C",
        "Layout.H₀", "Layout.Visible", "Layout.Other", "Layout.I", "Layout.slack", "Layout.Meets",
        "Layout.send", "Layout.receive", "Layout.Fixed", "Layout.Ψ", "Layout.siteCheckEdge",
        "Layout.Fixed.betheEntropy", "Layout.Progressive", "Layout.Progressive.cost",
        "Layout.Progressive.Endpoint", "Layout.Steps", "Layout.η", "Layout.wall", "Layout.line",
        "Layout.ring", "tailZ", "Cover", "Lift.cover", "Net", "Net.Keys", "Net.forward",
        "Net.reverse", "Net.Regular", "Net.hits", "Net.Code", "Net.Code.input", "Net.Code.sender",
        "Net.Code.accepts", "Net.Code.short", "Net.Code.side", "BP.normalize", "BP.rawRow",
        "BP.rawSite", "Net.startMsg", "Net.checkMsg", "Net.siteMsg", "Net.finalSite", "Net.decode",
        "Net.posterior", "Net.decide", "Net.output", "Net.Code.receiver", "Net.Code.failure",
        "Net.rounded", "Net.errBound", "Net.Code.Protected", "Plan", "Plan.net", "Plan.rounds",
        "MAC.Shape", "MAC.Shape.joint", "MAC.Family", "MAC.Family.bits", "MAC.Family.uses",
        "MAC.Family.wireBudget", "MAC.Family.encode", "MAC.Family.receive", "MAC.Family.read",
        "MAC.Family.write", "MAC.Family.learn", "MAC.Family.bound",
    )
    src = "import Capacity\nset_option format.width 100\nset_option pp.proofs false\n"
    src += "".join("#print Capacity." + n + "\n" for n in defs)
    src += "".join("#check " + n + "\n" for n in roots)
    output = checked([lean, "-j2", "--stdin"], env, source=src)
    if "warning:" in output or "error:" in output:
        raise SystemExit(output)
    (out / "statements.txt").write_text(output)


def build(args):
    lean, tools, lib = dependencies(args)
    modules, deps, roots = sources()
    with tempfile.TemporaryDirectory(prefix="capacity-lean-") as directory:
        root = Path(directory)
        (root / "Capacity").mkdir()
        env = os.environ.copy()
        env["LEAN_NUM_THREADS"] = "1"
        env["LEAN_PATH"] = os.pathsep.join(map(str, [root, *lib]))
        env.pop("CAPACITY_EXPORT", None)
        compile_project(lean, env, root, modules, deps, roots)
        export = root / "proofs.ndjson"
        if args.replay:
            env["CAPACITY_EXPORT"] = str(export)
        raw = checked([lean, "-j2", str(ROOT / "checks" / "Kernel.lean")], env)
        records = inventory(raw, modules, roots)
        if args.reports:
            reports(args.reports, lean, env, roots, records)
        if args.replay:
            verify_export(export, records)
            replay(root, env, tools, export)
            if args.keep_export:
                with export.open("rb") as src, args.keep_export.open("xb") as dst:
                    shutil.copyfileobj(src, dst)
                print("Saved the verified export.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packages", type=Path, default=PROJECT / ".lake/packages")
    parser.add_argument("--lean")
    parser.add_argument("--replay", action="store_true", help="Export all results and run three checkers.")
    parser.add_argument("--reports", type=Path, help="Write a declaration inventory and selected statements.")
    parser.add_argument("--keep-export", type=Path, help="Keep a checked Lean export in a new file.")
    args = parser.parse_args()
    if args.keep_export:
        args.replay = True
        if args.keep_export.exists() or not args.keep_export.parent.is_dir():
            parser.error("--keep-export needs a new filename in an existing directory")
    build(args)

