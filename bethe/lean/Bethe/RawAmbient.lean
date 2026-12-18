module
public import Bethe.RawBalance

@[expose] public section
namespace Bethe.Net
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}


/-- The state type contains *all* bounded forests. An isolated root
provides a reference probability for evaluating a continuous ball
function off the support, prior to proving any mass transport at the
proposed limiting probability measure. -/
def isolated (hc : 0 < c) (hW : 0 ≤ W) : Net c W where
  near _ := ∅
  b _ := 0
  w _ _ := 0
  x _ := 1
  u _ _ := 0
  sym := by simp
  forest := by
    intro i l k
    cases l <;> cases k <;> simp [Reduced]
  flip := by simp
  hb _ := ⟨le_rfl,hW⟩
  hw _ _ := ⟨le_rfl,hW⟩
  hx _ := one_allowed hc

def ambient (hc : 0 < c) (hW : 0 ≤ W) : Law c W :=
  let μ : Measure (Root c W) := Measure.dirac (isolated hc hW,0)
  have he : Reversible μ := by
    intro f hm _
    have h₁ : Measurable fun v : Root c W => ∑ j ∈ v.1.near v.2, f v.1 v.2 j :=
      meas_sum Pair.mrow fun j => (Pair.mcost hm).comp (measurable_id.prodMk measurable_const)
    have h₂ : Measurable fun v : Root c W => ∑ j ∈ v.1.near v.2, f v.1 j v.2 :=
      meas_sum Pair.mrow fun j => ((Pair.mcost hm).comp Pair.mrev).comp
        (measurable_id.prodMk measurable_const)
    rw [lintegral_dirac' _ h₁,lintegral_dirac' _ h₂]
    simp [isolated]
  he.law

def point (v : Root c W) := v.1.seen 0 v.2

theorem mpoint : Measurable (point (c:=c) (W:=W)) :=
  mdraw.comp (measurable_id.prodMk measurable_const)

def weak (μ : Measure (Root c W)) (hc : 0 < c) (hW : 0 ≤ W) (U : ℕ → Tree) :=
  ∀ (r : ℕ) (C : ℝ) (F : ∀ T : Tree, T.V → ℝ), Tree.BallTest r C F →
    Tendsto (fun n => ∫ v, F (U n) v ∂(U n).μ) atTop
      (𝓝 (∫ v, F (ambient hc hW).tree (point v) ∂μ))

def reads (μ : Measure (Root c W)) (U : ℕ → Tree) (P : Paint) :=
  ∀ (r : ℕ) (C : ℝ) (f : ℕ → ℝ), (∀ i, |f i| ≤ C) →
    Tendsto (fun n => (U n).test P r f) atTop (𝓝 (∫ v, f (v.1.code P r v.2) ∂μ))

theorem mcodes (P : Paint) (r : ℕ) : Measurable fun v : Root c W => v.1.code P r v.2 :=
  meas_select (f:=fun (v : Root c W) i => v.1.code P r i)
    (fun i => (mcode P r i).comp measurable_fst) measurable_snd

end
end Bethe.Net
