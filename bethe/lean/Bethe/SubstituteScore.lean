module
public import Bethe.Substitute

@[expose] public section
namespace Bethe.Tree.Omit
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T : Tree} {N n r i j R : ℕ} {a b c W t : ℝ} {x y : T.V → ℝ}
    {v : T.V} {A B : T.Omit N}

variable (A)

theorem score_eq (c W : ℝ) (x : T.V → ℝ) (v : T.V) :
    A.localScore c W x v = (A.net c W).utility c x v +
      (T.star (T.flip (A.charge c W x)) v - T.star (A.charge c W x) v)/2 := by
  have he : (A.net c W).vertex c x v = T.vertex c x v + T.star (A.charge c W x) v := by
    change site c (T.b v + ∑ i ∈ T.ports v, A.extra c W v i) (x v) =
      site c (T.b v) (x v) + ∑ i ∈ T.ports v, A.extra c W v i*x v
    rw [← sum_mul]
    unfold site;ring
  erw [localScore,A.link_eq,utility,he];ring

theorem score_int (hc : 0 < c) (hW : T.Bounded W) (hf : T.FiniteMean) (hx : T.Trial c x) :
    Integrable (A.localScore c W x) T.μ := by
  have hi := T.star_int hf (A.charge_m hx W) (A.charge_bound hc hx W)
  have hj := T.star_int hf (T.mflip (A.charge_m hx W))
    (fun v i h => A.charge_bound hc hx W _ _ (T.incidence v i h))
  rw [funext (A.score_eq c W x)]
  exact ((A.trial hx W).utility_int hc (A.bounded hW c) (A.finite hf _ _)).add
    ((hj.sub hi).div_const _)

theorem value_eq (hc : 0 < c) (hW : T.Bounded W) (hf : T.FiniteMean) (hx : T.Trial c x) :
    (A.net c W).value c x = ∫ v, A.localScore c W x v ∂T.μ := by
  have hi := T.star_int hf (A.charge_m hx W) (A.charge_bound hc hx W)
  have hj := T.star_int hf (T.mflip (A.charge_m hx W))
    (fun v i h => A.charge_bound hc hx W _ _ (T.incidence v i h))
  have hu : Integrable ((A.net c W).utility c x) T.μ :=
    (A.trial hx W).utility_int hc (A.bounded hW c) (A.finite hf _ _)
  rw [funext (A.score_eq c W x)]
  erw [integral_add hu ((hj.sub hi).div_const _),integral_div,integral_sub hj hi,
    T.transport hf _ (A.charge_m hx W) (A.charge_bound hc hx W),sub_self,zero_div,add_zero]
  rfl

theorem link_m (hc : 0 < c) (hx : T.Trial c x) (W : ℝ) : T.Messages (A.link c W x) :=
  fun i => Measurable.ite (A.test i)
    ((hx.meas.add (hx.meas.comp (T.mm i))).const_mul _) (hx.edge_m hc i)

theorem link_abs (hc : 0 < c) (hW : T.Bounded W) (hx : T.Trial c x) (v : T.V) (i : ℕ) :
    |A.link c W x v i| ≤ W + 2*toll c W := by
  have h := toll_nn c W
  unfold link
  split
  · rw [abs_of_nonneg (mul_nonneg h (add_nonneg (hx.unit hc _).1 (hx.unit hc _).1))]
    have hh := mul_le_mul_of_nonneg_left (add_le_add (hx.ok v).2 (hx.ok (T.move v i)).2) h
    linarith only [hh,hW.1]
  exact (hx.edge_abs hc hW _ _).trans (le_add_of_nonneg_right (by positivity))

theorem score_abs (hc : 0 < c) (hW : T.Bounded W) (hx : T.Trial c x) (v : T.V) :
    |A.localScore c W x v| ≤ log 2 + W + |log c| + T.degree v * (W+2*toll c W) / 2 := by
  refine (abs_add_le ..).trans (add_le_add (hx.vertex_abs hc hW _) ?_)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact div_le_div_of_nonneg_right (T.star_bound fun i _ => A.link_abs hc hW hx v i) (by norm_num)

variable {A}
theorem pays_more (hc : 0 < c) (hW : T.Bounded W) (hx : T.Trial c x) (hy : T.Trial c y)
    (h : x ≤ y) (v : T.V) (i : ℕ) :
    T.edge c y v i - T.edge c x v i ≤
      toll c W * ((y v + y (T.move v i)) - (x v + x (T.move v i))) := by
  let z := T.move v i
  have hw := T.hw v i
  obtain ⟨u,p,hu⟩ := Fit.exists_fit hc hw (hx.unit hc v) (hx.unit hc z)
  obtain ⟨u',p',hp⟩ := Fit.exists_fit hc hw (hy.unit hc v) (hx.unit hc z)
  have he {t : ℝ} (ht : UnitProb t) : Channel.shift c (T.w v i) t ≤ toll c W :=
    (le_abs_self _).trans ((Channel.shift_bound hc hw ht).trans (toll_le hc hw (hW.2.2 v i)))
  have h₁ := mul_le_mul_of_nonneg_left (he hu.hv) (sub_nonneg.mpr (h v))
  have h₂ := mul_le_mul_of_nonneg_left (he hp.hu) (sub_nonneg.mpr (h z))
  unfold edge
  linarith! only [h₁,h₂,hu.K_upper' hc hw (hy.unit hc v),hp.K_upper hc hw (hy.unit hc z)]

end
end Bethe.Tree.Omit
