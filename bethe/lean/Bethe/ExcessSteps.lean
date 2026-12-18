module
public import Bethe.WeightedTree

@[expose] public section
namespace Bethe.Excess
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.Tree
variable {T : Tree} {c w t a b p z : ℝ} {x : T.V → ℝ} {u : T.V → ℕ → ℝ}

theorem compare (hc : 0 < c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : T.FiniteMean) (hx : T.Trial c x)
    (h : ∀ᵐ v ∂T.μ, ∀ i ∈ T.ports v, bond c a (x v) (x (T.move v i)) ≤
      bond c b (x v) (x (T.move v i)) + z) :
    payoff T c a x ≤ payoff T c b x + intensity T * z := by
  have he : localGain T c a x ≤ᵐ[T.μ] fun v =>
      localGain T c b x v + (T.degree v : ℝ) * (z/2) := by
    filter_upwards [h] with v hv
    have hs := sum_le_sum hv
    rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hs
    unfold localGain Tree.degree
    linarith only [hs]
  have hi := integral_mono_ae (gain_int hc ha hf hx)
    ((gain_int hc hb hf hx).add (hf.mul_const (z/2))) he
  erw [integral_add (gain_int hc hb hf hx) (hf.mul_const _),integral_mul_const] at hi
  unfold payoff intensity
  linarith only [hi]

theorem increment_le (hc : 1 ≤ c) (hw : 0 ≤ w) (ht : 0 ≤ t) (hf : T.FiniteMean) :
    gap T c (w+t) ≤ gap T c w + intensity T*t := by
  have hp := zero_lt_one.trans_le hc
  obtain ⟨x,_,hx,_,he⟩ := optimizer hp (add_nonneg hw ht) hf
  rw [he]
  refine le_trans (compare hp (add_nonneg hw ht) hw hf hx (z:=t) ?_)
    (add_le_add (payoff_le hp hw hf hx) le_rfl)
  exact Eventually.of_forall fun v i _ => upper hc hw ht (hx.unit hp v) (hx.unit hp (T.move v i))

theorem fit_at (hw : 0 ≤ w) (h : (uniform T hw).BP c x u) :
    ∀ᵐ v ∂T.μ, ∀ i ∈ T.ports v,
      0 ≤ u v i ∧ x v = spin c (u v i + g c w (T.flip u v i)) := by
  filter_upwards [h.root,h.solved.balance,h.nonneg] with v hr he hn i hi
  exact ⟨hn i hi,hr.trans (congrArg (spin c) (he i hi).symm)⟩

theorem increment_ge (hc : 1 ≤ c) (hw : 0 ≤ w) (ht : 0 ≤ t) (hf : T.FiniteMean) :
    gap T c w ≤ gap T c (w+t) + intensity T*t^2 := by
  have hp := zero_lt_one.trans_le hc
  obtain ⟨x,u,hx,hs,he⟩ := optimizer hp hw hf
  rw [he]
  refine le_trans (compare hp hw (add_nonneg hw ht) hf hx (z:=t^2) ?_)
    (add_le_add (payoff_le hp (add_nonneg hw ht) hf hx) le_rfl)
  have he' := fit_at (T:=T) hw hs
  filter_upwards [he',T.ae_move he'] with v hv hn i hi
  obtain ⟨hl,ha⟩ := hv i hi
  obtain ⟨hr,hb⟩ := hn i hi _ (T.incidence v i hi)
  have hf' : T.flip u (T.move v i) (T.back v i) = u v i := T.flip_flip u hi
  rw [hf'] at hb
  exact sub_le_iff_le_add.mp (calibrated hc hw ht hl hr ha hb)

theorem several (hc : 1 ≤ c) (hw : 0 ≤ w) (ht : 0 ≤ t) (hf : T.FiniteMean) (n : ℕ) :
    gap T c w ≤ gap T c (w+n*t) + n*(intensity T*t^2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := increment_ge hc (show 0 ≤ w + n*t by positivity) ht hf
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
    linarith only [ih,he]

theorem monotone (hc : 1 ≤ c) (hf : T.FiniteMean) (ha : 0 ≤ a) (hab : a ≤ b) :
    gap T c a ≤ gap T c b := by
  by_contra! h
  have ht := sub_nonneg.mpr hab
  have hd := sub_pos.mpr h
  have hi := intensity_nn T
  obtain ⟨n,hn⟩ := exists_nat_gt (intensity T*(b-a)^2/(gap T c a-gap T c b))
  have hp : (0:ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have he := several hc ha (show 0 ≤ (b-a)/n by positivity) hf n
  rw [mul_div_cancel₀ _ hp.ne',add_sub_cancel,show (n:ℝ)*(intensity T*((b-a)/n)^2) =
    intensity T*(b-a)^2/n by field_simp] at he
  have hl : intensity T*(b-a)^2/n < gap T c a-gap T c b :=
    (div_lt_iff₀ hp).mpr (by rw [mul_comm _ (n:ℝ)];exact (div_lt_iff₀ hd).mp hn)
  linarith only [he,hl]

end
end Bethe.Excess
