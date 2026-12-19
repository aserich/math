#!/bin/sh
# Pinned, isolated rebuild. ODDSPIN_BUILD may point at a previous build directory.
set -eu
cd "$(dirname "$0")"
base=$PWD
work=${ODDSPIN_BUILD:-"$base/.work"}
mkdir -p "$work/project"
work=$(cd "$work" && pwd)
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
export MATHLIB_NO_CACHE_ON_UPDATE=1
cp lakefile.toml lake-manifest.json lean-toolchain "$work/project/"
python3 tools/fetch.py "$work/project"
cd "$work/project"
lean --version
case "${1:-}" in
  --cache) nice -n 15 lake exe cache get; shift ;;
esac
nice -n 15 lake build +OAI.Probability.DilutedSpin.Main
(
  export LEAN_PATH="$(lake env printenv LEAN_PATH):."
  for mod in OddLower Prescribed ContactMGF ContactRoot ContactMax ContactTrees \
      ContactInsertion ContactCounts ContactSlope ContactFee ContactVariation \
      ContactPressure ContactTheorem ContactSlack ContactRobust \
      Hybrid Secant SecantContact Pivot Insert UnaryTower \
      Letter RootField UniformMove FreshSlot Packed Frame \
      FrameMean FrameAccess FrameEdge FrameField Draw Attach \
      Receive OneMove Balance Equip Trajectory PhysicalBoard \
      SiteSplit Point Allocation Thin StarOrder Signs \
      Retain Samples SetMean Occupancy Erasure Coupling \
      Game Reference Extract Successes CountMismatch PoissonGraph \
      Passage PoissonUpper BlockLaw FairModel Bridge Extrema \
      Upper \
      TaylorSign Feature GramLaw Envelope Fraction GramBlock \
      Action Reversal Batch FairGram Split Halving \
      Optional Approximation Influence Tangent FirstVariation Stationary \
      Source Splice TiltedSite Arm Cloud Response \
      Question Reindex Empirical Patterns Outside OutsideLog \
      Compare Columns Rows Branches StarQuestion Rectangle \
      SideBySide Single OldTest ExtraClauses PredictExtra Laboratory \
      Buckets ApproxNet ApproxScatter ApproxAll ApproxLimit PoissonBudget \
      Costs JointTests Reactions TestCriterion CavityCriterion \
      Decor NewObservable LiftSpace LiftTest LiftReading LiftClause \
      FiniteImage PoissonImage EnergyLaw Symmetry CompoundTest RateErrors \
      FixedCounts MeanTest LocalMean LocalGains LocalExchange ExchangeSites \
      SwapBound ProbeRow LocalSwap LocatedRow RowEnergy RowMove \
      ProbeLaw PressureRows PressureRate PressureMove LocalBudget BulkLimits \
      BulkStep BulkSwap PhysicalFamily PhysicalNet PhysicalScatter PhysicalIntegral \
      PhysicalCost ReadExperiments ReadCost ReadBounds BestField BestShift \
      ReservoirSelection ReservoirBound SignedFormula \
      StationaryClass StationaryLimit StationaryFormula Solutions Thermal Frozen \
      GroundLimit SatGame Martingale Distance MeanLimit MaxXOR \
      Resample Collision Distinct DistinctLimit \
      Reorder Unshuffle Objective ThermalCSP Optimum Predicates \
      Audit; do
    echo "Compiling $mod"
    cp "$base/$mod.lean" .
    nice -n 15 lean "-j$LEAN_NUM_THREADS" -o "$mod.olean" "$mod.lean"
  done
)
case "${1:-}" in
  "") exit 0 ;;
  --replay) ;;
  *) echo "Use ./verify.sh [--cache] [--replay]" >&2; exit 2 ;;
esac
# Use Lean 4.36's standalone export writer under 4.34.1. The proof
# sources, proof dependencies and elaboration stay at their pins.
: "${LEAN436_HOME:?Set LEAN436_HOME to the 4.36.0 prefix with replay tools}"
out="$work/replay"
mkdir -p "$out/LeanExport"
cp lean-toolchain "$out/"
cp "$LEAN436_HOME/src/lean/LeanExport/Basic.lean" "$out/LeanExport/"
sed '/^import LeanExport.Parse/d' "$LEAN436_HOME/src/lean/LeanExport.lean" >"$out/LeanExport.lean"
(
  cd "$out"
  LEAN_PATH=. lean -o LeanExport/Basic.olean LeanExport/Basic.lean
)
(
  export LEAN_PATH="$(lake env printenv LEAN_PATH):.:$out"
  nice -n 15 lean --run "$out/LeanExport.lean" Audit -- CheckedResults >"$out/roots.ndjson"
)
(
  cd "$out"
  test -s roots.ndjson
  shasum -a 256 roots.ndjson
  wc -lc roots.ndjson
  printf '%s\n' '{"use_stdin":false,"export_file_path":"roots.ndjson","permitted_axioms":["propext","Classical.choice","Quot.sound"],"unpermitted_axiom_hard_error":true,"num_threads":1,"nat_extension":true,"string_extension":true}' >nanoda.json
  nice -n 15 "$LEAN436_HOME/bin/nanoda_bin" nanoda.json
  echo 'Nanoda replay passed'
  nice -n 15 "$LEAN436_HOME/bin/leanchecker" --from-export roots.ndjson
  echo 'Lean kernel replay passed'
)
# The Decidable declaration changed in 4.36. Use the 4.34 Lean4Lean
# primitive rules and the upstream fresh-environment API.
rev=0048ed71e784ecb5344de3c056cc415e8564f016
l4l="$work/lean4lean"
if [ ! -e "$l4l" ]; then
  git clone --quiet --filter=blob:none --single-branch https://github.com/digama0/lean4lean.git "$l4l"
  git -C "$l4l" checkout --quiet --detach "$rev"
fi
test "$(git -C "$l4l" rev-parse HEAD)" = "$rev"
(
  cd "$l4l"
  git diff --exit-code "$rev" -- Lean4Lean Lean4Lean.lean
  cp "$base/tools/ReplayRoots.lean" .
  git show "$rev:lakefile.toml" >lakefile.toml
  printf '\n[[lean_exe]]\nname = "ReplayRoots"\nroot = "ReplayRoots"\nsupportInterpreter = true\n' >>lakefile.toml
  ELAN_TOOLCHAIN=leanprover/lean4:v4.34.1 nice -n 15 lake build ReplayRoots
)
LEAN_PATH="$(lake env printenv LEAN_PATH):." nice -n 15 "$l4l/.lake/build/bin/ReplayRoots" Audit CheckedResults
