module
public import Bethe.CutField

@[expose] public section
namespace Bethe.Tree.Omit
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T : Tree} {N n r i j R : ℕ} {a b c W t : ℝ} {x y : T.V → ℝ}
    {v : T.V} {A B : T.Omit N}

variable (hab : B.includes A) (hc : 0 < c) (hW : T.Bounded W) (hf : T.FiniteMean)
    (hx : (A.net c W).Wins c x) (hy : (B.net c W).Greatest c y)

/-- View the old solution on the common retained graph by moving
its inputs from newly deleted bonds to the external fields. -/
def effective (B A : T.Omit N) (c W : ℝ) (x : T.V → ℝ) (v : T.V) :=
  T.b v + ∑ i ∈ T.ports v, if B.drop v i then A.signal c W x v i else 0

include hc hW in
theorem effective_le (A B : T.Omit N) (x : T.V → ℝ) (v : T.V) :
    B.effective A c W x v ≤ (B.net c W).b v := by
  refine add_le_add le_rfl (sum_le_sum fun i _ => ?_)
  unfold extra
  split
  · exact (le_abs_self _).trans (A.signal_abs hc hW x v i)
  exact le_rfl

include hab in
theorem effective_eq (c W : ℝ) (x : T.V → ℝ) (v : T.V) :
    (B.net c W).total c (B.effective A c W x) (T.msg c x) v = A.depth c W x v := by
  change B.effective A c W x v + (∑ i ∈ (T.ports v).filter (B.live v),
    T.receive c (T.msg c x) v i) = _
  rw [effective,add_assoc,sum_filter,← sum_add_distrib,depth,star]
  refine congrArg (T.b v + ·) (sum_congr rfl fun i hi => ?_)
  by_cases hb : B.drop v i
  · simp [live,hb]
  simp [live,hb,signal,mt (hab v i hi) hb]

include hab hc hW hf hx in
theorem effective_solves :
    (B.net c W).Solves c (B.effective A c W x) (T.msg c x) := by
  refine ⟨(A.original hx.1).msg_m hc,?_⟩
  have hh : ∀ᵐ v ∂T.μ, ∀ i ∈ (B.net c W).ports v,
      T.msg c x v i = (B.net c W).update c (B.effective A c W x) (T.msg c x) v i := by
    filter_upwards [A.depth_balance hc hW hf hx] with v h i hi
    have he := (B.mem c W).mp hi
    have ha := mt (hab v i he.1) he.2
    have hm := h i he.1
    erw [out,signal,ite_eq_right ha,ite_eq_right ha] at hm
    apply add_right_cancel (b:= (B.net c W).receive c (T.msg c x) v i)
    erw [update_add _ _ _ _ _ _ hi,effective_eq hab]
    exact hm
  exact hh

include hab hc hW hf hx hy

theorem depth_mono : A.depth c W x ≤ᵐ[T.μ] B.depth c W y := by
  have ht := greater hab hc hW hf hx hy
  filter_upwards [ht,A.depth_root hc hW hf hx,B.depth_root hc hW hf hy.1] with v hv h₁ h₂
  exact (spin_strict hc).le_iff_le.mp (h₁.symm.trans_le (hv.trans_eq h₂))

theorem common_order : (B.net c W).Below (T.msg c x) (T.msg c y) := by
  refine (effective_solves hab hc hW hf hx).ordered
    (hy.1.bp hc (B.bounded hW c) (B.finite hf _ _)).solved hc (B.bounded hW c)
    (B.finite hf _ _) (Eventually.of_forall (effective_le hc hW A B x)) ?_
  exact (depth_mono hab hc hW hf hx hy).mono fun v h =>
    (effective_eq hab c W x v).trans_le (h.trans_eq (B.depth_eq c W y v))

theorem signal_mono : T.Below (A.signal c W x) (B.signal c W y) := by
  have he : ∀ᵐ v ∂T.μ, ∀ i ∈ (B.net c W).ports v, T.msg c x v i ≤ T.msg c y v i :=
    common_order hab hc hW hf hx hy
  filter_upwards [T.ae_move he] with v hv i hi
  by_cases hb : B.drop v i
  · conv_rhs => rw [signal,ite_eq_left hb]
    exact (le_abs_self _).trans (A.signal_abs hc hW _ _ _)
  have he' := hv i hi _ ((B.net c W).incidence _ _ ((B.mem c W).mpr ⟨hi,hb⟩))
  rw [signal,signal,ite_eq_right hb,ite_eq_right (mt (hab v i hi) hb)]
  exact g_mono hc (T.hw v i) he'

theorem out_mono : T.Below (A.out c W x) (B.out c W y) := by
  filter_upwards [A.out_eq hc hW hf hx,B.out_eq hc hW hf hy.1,
    signal_mono hab hc hW hf hx hy] with v h₁ h₂ h i hi
  rw [h₁ i hi,h₂ i hi]
  exact add_le_add le_rfl (sum_le_sum fun _ hj => h _ (mem_of_mem_erase hj))

end
end Bethe.Tree.Omit
