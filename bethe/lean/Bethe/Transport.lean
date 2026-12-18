module
public import Bethe.World

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable (T : Bethe.Tree) {c W L t s : ℝ} {d k r n : ℕ}


theorem Cap.finite {T : Tree} (h : T.Cap d) : T.FiniteMean :=
  int_bound (meas_discrete (fun n : ℕ => (n:ℝ)) T.mdegree) (L:=(d:ℝ))
    (fun v => by rw [abs_of_nonneg (Nat.cast_nonneg _)];exact_mod_cast h v)

theorem star_int (hf : T.FiniteMean) {f : T.V → ℕ → ℝ}
    (hm : ∀ i, Measurable (fun v => f v i))
    (hb : ∀ v, ∀ i ∈ T.ports v, |f v i| ≤ L) : Integrable (T.star f) T.μ := by
  unfold FiniteMean at hf
  exact (hf.mul_const L).mono' (T.mstar hm).aestronglyMeasurable (Eventually.of_forall fun v =>
    by rw [Real.norm_eq_abs];exact T.star_bound (hb v))

theorem star_pos (f : T.V → ℕ → ℝ) (hm : ∀ i, Measurable (fun v => f v i))
    (hb : ∀ v, ∀ i ∈ T.ports v, 0 ≤ f v i) :
    (∫ v, T.star f v ∂T.μ) = (∫⁻ v, ∑ i ∈ T.ports v, ENNReal.ofReal (f v i) ∂T.μ).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (f:=T.star f) (Eventually.of_forall fun v => sum_nonneg (hb v))
    (T.mstar hm).aestronglyMeasurable]
  congr 1
  exact lintegral_congr (fun v => ENNReal.ofReal_sum_of_nonneg (hb v))

theorem transport_pos (f : T.V → ℕ → ℝ) (hm : ∀ i, Measurable (fun v => f v i))
    (hb : ∀ v, ∀ i ∈ T.ports v, 0 ≤ f v i) :
    (∫ v, T.star f v ∂T.μ) = ∫ v, T.star (T.flip f) v ∂T.μ := by
  rw [star_pos T f hm hb,star_pos T _ (T.mflip hm) (fun v i hi => hb _ _ (T.incidence v i hi))]
  exact congrArg ENNReal.toReal (T.balance (fun v i => ENNReal.ofReal (f v i))
    (fun i => (hm i).ennreal_ofReal))

theorem transport (hf : T.FiniteMean) (f : T.V → ℕ → ℝ)
    (hm : ∀ i, Measurable (fun v => f v i))
    (hb : ∀ v, ∀ i ∈ T.ports v, |f v i| ≤ L) :
    (∫ v, T.star f v ∂T.μ) = ∫ v, T.star (T.flip f) v ∂T.μ := by
  have h := T.transport_pos (fun v i => f v i + L) (fun i => (hm i).add measurable_const)
    (fun v i hi => by linarith only [(abs_le.mp (hb v i hi)).1])
  have hc : Integrable (T.star (fun _ _ => L)) T.μ :=
    T.star_int hf (fun _ => measurable_const) fun _ _ _ => le_rfl
  have h1 := T.star_int hf hm hb
  have h2 := T.star_int hf (T.mflip hm) (fun v i hi => hb _ _ (T.incidence v i hi))
  unfold star flip at *
  simp only [sum_add_distrib,integral_add h1 hc,integral_add h2 hc] at h
  exact add_right_cancel h

/-- Null sets remain null when viewed from any incident port. No
integrability of the degree is used in this assertion. -/
theorem ae_move {p : T.V → Prop} (hp : ∀ᵐ v ∂T.μ, p v) :
    ∀ᵐ v ∂T.μ, ∀ i ∈ T.ports v, p (T.move v i) := by
  let A := toMeasurable T.μ {v | ¬p v}
  have hn : T.μ A = 0 := (measure_toMeasurable _).trans (ae_iff.mp hp)
  let f (v : T.V) (_ : ℕ) := if v ∈ A then (1:ℝ≥0∞) else 0
  have hm (i : ℕ) : Measurable (fun v => f v i) :=
    Measurable.ite (measurableSet_toMeasurable _ _) measurable_const measurable_const
  have he : ∫⁻ v, T.star (T.flip f) v ∂T.μ = 0 := by
    rw [show (∫⁻ v, T.star (T.flip f) v ∂T.μ) = ∫⁻ v, T.star f v ∂T.μ from (T.balance f hm).symm]
    apply (lintegral_eq_zero_iff (T.mstar hm)).mpr
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hn] with v hv
    simp [star,f,hv]
  filter_upwards [(lintegral_eq_zero_iff (T.mstar (T.mflip hm))).mp he] with v hv i hi
  by_contra h
  have ha : T.move v i ∈ A := subset_toMeasurable _ _ h
  have ht : T.flip f v i ≤ T.star (T.flip f) v :=
    single_le_sum (f:=T.flip f v) (fun _ _ => bot_le) hi
  rw [hv] at ht
  simp [flip,f,ha] at ht

end
end Bethe.Tree
