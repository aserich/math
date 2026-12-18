module
public import Bethe.Above

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Labels
variable {T S : Tree} {D E : Scope} {r s k d i j n : ℕ} {a c W ε : ℝ} {x y : T.V × Ω}

/-- A pruning of a common tree, with a choice of new root state over
each old state. This packages both degree truncations and openings. -/
structure Reduced (T : Tree) where
  S : Tree
  site : T.V → S.V
  sub : ∀ v, S.ports (site v) ⊆ T.ports v
  move : ∀ v i, S.move (site v) i = site (T.move v i)
  back : ∀ v i, S.back (site v) i = T.back v i
  mark : ∀ v, S.b (site v) = T.b v

namespace Reduced
variable (A : T.Reduced) (U : ℕ → T.Reduced)

def ports (v : T.V) := A.S.ports (A.site v)

def stable := ∀ᵐ v ∂T.μ, ∀ᶠ n in atTop, (U n).ports v = A.ports v

theorem branches (g : ℝ → ℝ≥0∞) (r : ℕ) (v : T.V) (i : ℕ) :
    A.S.branch (g ∘ A.S.b) (r+1) (A.site v) i =
    g (T.b v) + ∑ j ∈ (A.ports v).erase i,
      A.S.branch (g ∘ A.S.b) r (A.site (T.move v j)) (T.back v j) := by
  simp only [ports,branch,Function.comp_apply,A.mark,flip,A.move,A.back]

theorem balls (g : ℝ → ℝ≥0∞) (r : ℕ) (v : T.V) :
    A.S.ballMass (g ∘ A.S.b) r (A.site v) =
    g (T.b v) + ∑ j ∈ A.ports v,
      A.S.branch (g ∘ A.S.b) r (A.site (T.move v j)) (T.back v j) := by
  simp only [ports,ballMass,star,Function.comp_apply,A.mark,flip,A.move,A.back]

variable {A U}
theorem fixed_branches (h : A.stable U) (g : ℝ → ℝ≥0∞) (r : ℕ) :
    ∀ᵐ v ∂T.μ, ∀ᶠ n in atTop, ∀ i,
      (U n).S.branch (g ∘ (U n).S.b) r ((U n).site v) i =
        A.S.branch (g ∘ A.S.b) r (A.site v) i := by
  induction r with
  | zero => exact Eventually.of_forall fun _ => Eventually.of_forall fun _ _ => rfl
  | succ r ih =>
    filter_upwards [h,T.ae_move ih] with v hv he
    filter_upwards [hv,(eventually_all_finset (T.ports v)).mpr he] with n hn hh i
    rw [branches,branches,hn]
    exact congrArg (_ + ·) (sum_congr rfl fun j hj =>
      hh j (A.sub v (mem_of_mem_erase hj)) (T.back v j))

theorem fixed_balls (h : A.stable U) (g : ℝ → ℝ≥0∞) (r : ℕ) :
    ∀ᵐ v ∂T.μ, ∀ᶠ n in atTop,
      (U n).S.ballMass (g ∘ (U n).S.b) r ((U n).site v) =
        A.S.ballMass (g ∘ A.S.b) r (A.site v) := by
  filter_upwards [h,T.ae_move (fixed_branches h g r)] with v hv he
  filter_upwards [hv,(eventually_all_finset (T.ports v)).mpr he] with n hn hh
  rw [balls,balls,hn]
  exact congrArg (_ + ·) (sum_congr rfl fun j hj => hh j (A.sub v hj) (T.back v j))

theorem fixed_bonus (h : A.stable U) (c : ℝ) (r : ℕ) :
    ∀ᵐ v ∂T.μ, ∀ᶠ n in atTop,
      (U n).S.localBonus c r ((U n).site v) = A.S.localBonus c r (A.site v) := by
  filter_upwards [fixed_balls h (fun _ => 1) r,fixed_balls h ENNReal.ofReal r] with v hc hl
  filter_upwards [hc,hl] with n hn he
  change (U n).S.count r ((U n).site v) = A.S.count r (A.site v) at hn
  change (U n).S.load r ((U n).site v) = A.S.load r (A.site v) at he
  simp only [localBonus,hn,he]

end Reduced

def Decision.reduced (F : T.Decision) : T.seeds.Reduced :=
  ⟨F.opened,id,fun _ => filter_subset ..,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩

def Decision.chopped (F : (T.cut d).Decision) : T.seeds.Reduced :=
  ⟨F.opened,id,fun x => Subset.trans (filter_subset _ _) (T.cut_sub d x.1),
    fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩

end
end Bethe.Tree
