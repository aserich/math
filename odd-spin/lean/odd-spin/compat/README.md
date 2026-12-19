# Part I in the Lean 4.36.0 proof

The finite-volume input to the separation theorem is proved in this tree.
The build imports Lean sources from this directory. It needs no exported
theorem, compiled object or additional axiom from another Lean version.
The [original finite-game project](../../finite-game/) and the
[pinned upstream sources](../../family-221/) are separate and unchanged.

## Provenance and changes

The subdirectory `OAI/` ports the 405 files in the
[Family 221 source manifest](../../finite-game/tools/upstream.sha256)
from OpenAI's mathematics repository, revision
`d8a83e95f2784780115951f4e26343f0de305676`. The 165 modules alongside it
come from `finite-game/`. See the [Apache 2.0 license](LICENSE) and
the attribution at the start of [Prescribed.lean](Prescribed.lean).
The two original audits stay with their respective projects.

The port uses Lean's module system with public imports and exposed
declarations. The name `PartOneProof` replaces `OddSpin` in the Part I
sources to avoid collisions. [Core36.lean](OAI/Core36.lean) lists a
smaller set of Mathlib imports. [Uniform36.lean](OAI/Probability/DilutedSpin/Uniform36.lean)
constructs the uniform mass function on a nonempty finite type from
its reciprocal cardinality. The remaining changes adapt Mathlib APIs,
type annotations and local proofs.

## Inspect the changes

From `lean/odd-spin/`, run either comparison with Python 3.

```sh
python3 compat/port_diff.py > /tmp/odd-spin-normalized.diff
python3 compat/port_diff.py --raw > /tmp/odd-spin-raw.diff
```

Both commands first check the 405 original hashes. The default comparison
omits the port notices, module directives, public-import changes,
namespace substitution, the switch from `Mathlib` to `OAI.Core36`, blank
lines and indentation. It reports 33 changed files among 570 pairs
and prints both new helper modules. Its line numbers refer to the
normalized text. The raw comparison includes every change, with source
line numbers. These comparisons are provenance aids. The kernel checks
run on the compiled proof itself via [verify.sh](../verify.sh).

## Follow the dependency

[SignedFormula.lean](SignedFormula.lean) identifies the finite-game limit.
[StationaryFormula.lean](StationaryFormula.lean) realizes its least
stationary value. The [4.36.0 bridge](../OddSpin/PhysicalLimit.lean)
passes to the compact cavity equation in the weak fair-sign regime.
[SelectedPressure.lean](../OddSpin/SelectedPressure.lean) compares that
same limiting pressure with the infimum over arbitrary finite meshes.
