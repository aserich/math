module
public import Bethe.GWPopulation

@[expose] public section
namespace Bethe.GW.Branch
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.Tree
variable {W c : ℝ} {D : Data W} [D.Positive] (B : Branch D)

variable {w p : ℝ}

variable (hw : 0 ≤ w) (hc : 0 < c)

/-- A zero field and a common edge activity. Other marks of the
underlying probability space are ignored, including on null sets. -/
abbrev uniform : Tree :=
  { B.tree with
    b := fun _ => 0
    w := fun _ _ => w
    mb := measurable_const
    mw := fun _ => measurable_const
    hb := fun _ => le_rfl
    hw := fun _ _ => hw
    same := fun _ _ _ => rfl }

theorem uniform_bounded : (B.uniform hw).Bounded w :=
  ⟨hw,fun _ => hw,fun _ _ => le_rfl⟩

theorem uniform_base : (B.uniform hw).B₀ c = log (1+c) + D.mean*baseBond c w / 2 := by
  have he (v : B.V) : (B.uniform hw).star
      (fun a i => baseBond c ((B.uniform hw).w a i)) v = ↑v.1.1 * baseBond c w := by
    change (∑ _i ∈ range v.1.1, baseBond c w) = _
    rw [sum_const,card_range,nsmul_eq_mul]
  have ht : (∫ v, (v.1.1:ℝ) ∂B.vertices) = D.mean :=
    expectation (measurePreserving_fst (ν:=B.grove))
      (meas_discrete (fun i : ℕ => (i:ℝ)) measurable_fst)
  unfold B₀
  simp_rw [he]
  erw [integral_mul_const,ht]

theorem uniform_same (hz : ∀ᵐ s ∂D.sites, s.2.val = 0)
    (hu : ∀ᵐ e ∂D.weights, e.val = w) :
    B.tree.Same (B.uniform hw) := by
  have ha : ∀ᵐ v ∂B.vertices, B.tree.b v = 0 :=
    measurePreserving_fst.quasiMeasurePreserving.ae hz
  have he : ∀ᵐ v ∂B.vertices, ∀ i, B.tree.w v i = w := by
    refine ae_all_iff.mpr fun i => ?_
    have ht : MeasurePreserving (fun v : B.V => (v.2 i).1.1) B.vertices D.weights :=
      measurePreserving_fst.comp (measurePreserving_fst.comp
        ((single B.armLaw i).comp measurePreserving_snd))
    exact ht.quasiMeasurePreserving.ae hu
  intro P r f _
  have hh : ∀ᵐ v ∂B.vertices, B.tree.code P r v = (B.uniform hw).code P r v := by
    induction r with
    | zero =>
      filter_upwards [ha] with v hv
      change number (P.mark (B.tree.b v), B.tree.degree v) = number (P.mark 0, B.tree.degree v)
      change B.tree.b v = 0 at hv
      rw [hv]
    | succ r ih =>
      filter_upwards [ih,B.tree.ae_move ih,he] with v hv hm hv'
      exact Tree.code_intro hv (Equiv.refl _) (fun i => congrArg P.mark (hv' i.val))
        (fun i => hm _ i.property)
  exact integral_congr_ae (hh.mono fun _ hv => congrArg f hv)

theorem reaches (n : ℕ) {v : B.V} {i : ℕ} (hi : i ∈ B.tree.ports v) :
    (B.uniform hw).probability hc n v i = B.reach (theta c w) n (B.own v i) := by
  induction n generalizing v i with
  | zero => exact (B.uniform hw).prob_zero hc v i
  | succ n ih =>
    rw [prob_step,young,reach]
    have he := B.site_own (v:=v) (i:=i) (mem_range.mp hi)
    change root (B.tip (B.own v i)) = v.1 at he
    dsimp only [Branch.count]
    rw [he,limbs_own]
    apply congrArg (1 - ·)
    refine (prod_congr rfl ?_).trans (product_skip (mem_range.mp hi) (fun j =>
      1-theta c w * B.reach (theta c w) n (v.2 j).2))
    intro j hj
    have hh := ih (B.tree.incidence v j (mem_erase.mp hj).2)
    have ht : B.own (B.move v j) (B.back v j) = (v.2 j).2 := B.own_attach ..
    exact congrArg (fun z => 1-theta c w*z) (hh.trans
      (congrArg (B.reach (theta c w) n) ht))

end
end Bethe.GW.Branch
