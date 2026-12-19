module

public import OddSpin.StepStability

@[expose] public section
open MeasureTheory Real Filter Topology Set
namespace OddSpin.Heat
noncomputable section

/-!
# A differential estimate uniform at moving endpoints

Use one reference coefficient R throughout. The error in comparing
U_B and U_C is proportional both to ∫|B-C| and to their distances
from R. The intermediate coefficients can have arbitrarily many jumps.
-/

def pairing (a b : ℝ) (Γ B C : ℝ → ℝ) :=
  ∫ t in a..b, (B t-C t)*(Γ t/2)

variable {Γ B C R : ℝ → ℝ} {U V Z : ℝ → Leaf} {a b c s t : ℝ}

lemma pairing_int (h : Continuous Γ) (hb : Profile B) (hc : Profile C) (a b : ℝ) :
    IntervalIntegrable (fun t => (B t-C t)*(Γ t/2)) volume a b :=
  ((hb.int a b).sub (hc.int a b)).mul_continuousOn (h.div_const _).continuousOn

lemma pairing_add (h : Continuous Γ) (hb : Profile B) (hc : Profile C) (a s b : ℝ) :
    pairing a b Γ B C = pairing a s Γ B C + pairing s b Γ B C :=
  (intervalIntegral.integral_add_adjacent_intervals
    (pairing_int h hb hc a s) (pairing_int h hb hc s b)).symm

lemma pairing_flat (hab : a ≤ b) (Γ : ℝ → ℝ)
    {m n : Coeff} (f : Flat B a b m) (g : Flat C a b n) :
    pairing a b Γ B C = (m.val-n.val)/2 * ∫ t in a..b, Γ t := by
  rw [pairing,← intervalIntegral.integral_const_mul]
  exact eq_integral hab fun t ht => by rw [f t ht,g t ht]; ring

lemma continuous_primitive {g : ℝ → ℝ} (h : Continuous g) (a t : ℝ) :
    HasDerivAt (fun u => ∫ z in a..u, g z) (g t) t :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable a t)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

lemma integrate_error {f g : ℝ → ℝ} {α M : ℝ}
    (hab : a < b) (hf : Continuous f) (hg : Continuous g) {f' : ℝ → ℝ}
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hb : ∀ t ∈ Ioo a b, |f' t+α*g t| ≤ M) :
    |f b-f a + α*(∫ t in a..b, g t)| ≤ (b-a)*M := by
  let k := fun t => ∫ z in a..t, g z
  have hk : Continuous k := continuous_iff_continuousAt.mpr fun t =>
    (continuous_primitive hg a t).continuousAt
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (fun t => f t + α*k t) (fun t => f' t+α*g t)
    hab (hf.add (continuous_const.mul hk)).continuousOn
    (fun t ht => (hd t ht).add ((continuous_primitive hg a t).const_mul _))
  have h := hb t ht
  rw [he,abs_div,abs_of_pos (sub_pos.mpr hab),div_le_iff₀ (sub_pos.mpr hab)] at h
  have hz : k a = 0 := by simp [k]
  rw [hz,mul_zero,add_zero,add_sub_right_comm,mul_comm M] at h
  exact h

def budget (a b : ℝ) (R B C : ℝ → ℝ) (A K D : ℝ) :=
  (dist₁ a b R B+(b-a)*(A+K)/2)*D + dist₁ a b B C*K

lemma budget_add (hr : Profile R) (hb : Profile B) (hc : Profile C) (a s b A K D : ℝ) :
    budget a b R B C A K D = budget a s R B C A K D + budget s b R B C A K D := by
  unfold budget
  rw [hr.add hb a s b,hb.add hc a s b]
  ring

namespace Window

variable (W : Window) {A K D : ℝ}

def gap (U V : ℝ → Leaf) (t : ℝ) :=
  W.E t (fun x => (U t).F x - (V t).F x)

def estimate (R B C : ℝ → ℝ) (U V : ℝ → Leaf) (A K D a b : ℝ) :=
  |W.gap U V b-W.gap U V a + pairing a b W.Γ B C| ≤ budget a b R B C A K D

lemma estimate.add (hr : Profile R) (hb : Profile B) (hc : Profile C)
    (hu : W.estimate R B C U V A K D a t) (hv : W.estimate R B C U V A K D t b) :
    W.estimate R B C U V A K D a b := by
  unfold estimate
  rw [budget_add hr hb hc a t b,pairing_add W.Γ_cont hb hc a t b]
  convert (abs_add_le _ _).trans (add_le_add hu hv) using 2
  ring

lemma estimate_piece (ha : W.a ≤ a) (hab : a < b) (hb : b ≤ W.b)
    (hr : Flat R W.a W.b W.m) (hu : Piece B U a b) (hv : Piece C V a b)
    (h₁ : ∀ t ∈ Ioo a b, ∀ x, |(U t).u x - (W.P t).u x| ≤ A)
    (h₂ : ∀ t ∈ Ioo a b, ∀ x, |(V t).u x - (W.P t).u x| ≤ K)
    (h₃ : ∀ t ∈ Ioo a b, ∀ x, |(U t).u x - (V t).u x| ≤ D) :
    W.estimate R B C U V A K D a b := by
  obtain ⟨m,f,u⟩ := hu
  obtain ⟨n,g,v⟩ := hv
  have h₀ : Flat R a b W.m := fun z hz => hr _ (Ioo_subset_Ioo ha hb hz)
  let G := fun t => W.E t (fun x => ((U b).path m b t).F x - ((V b).path n b t).F x)
  have he (t : ℝ) (ht : t ∈ Icc a b) : W.gap U V t = G t := by
    unfold gap G; rw [u _ ht,v _ ht]
  have hd (t : ℝ) (ht : t ∈ Ioo a b) :=
    W.diff_deriv (U b) (V b) m n hb (ha.trans_lt ht.1) ht.2
  unfold estimate budget
  rw [pairing_flat hab.le W.Γ f g,he _ ⟨hab.le,le_rfl⟩,he _ ⟨le_rfl,hab.le⟩,
    flat_dist hab.le h₀ f,flat_dist hab.le f g]
  have hg : Continuous G := W.E_cont (((U b).family_F m b).sub ((V b).family_F n b))
  refine (integrate_error (M:=(Leaf.delta W.m m+(A+K)/2)*D + Leaf.delta m n*K)
    hab hg W.Γ_cont hd ?_).trans (le_of_eq (by ring))
  intro t ht
  have hx := h₁ t ht
  have hy := h₂ t ht
  have hz := h₃ t ht
  rw [u _ (Ioo_subset_Icc_self ht)] at hx hz
  rw [v _ (Ioo_subset_Icc_self ht)] at hy hz
  exact W.drift_bound _ _ _ _ ⟨ha.trans ht.1.le,ht.2.le.trans hb⟩ hx hy hz

theorem transport (hr : Profile R) (hb : Profile B) (hc : Profile C)
    (hr' : Flat R W.a W.b W.m)
    (ha : W.a ≤ W.b) (hu : Run B U W.a W.b) (hv : Run C V W.a W.b)
    (h₁ : ∀ t ∈ Ioo W.a W.b, ∀ x, |(U t).u x - (W.P t).u x| ≤ A)
    (h₂ : ∀ t ∈ Ioo W.a W.b, ∀ x, |(V t).u x - (W.P t).u x| ≤ K)
    (h₃ : ∀ t ∈ Ioo W.a W.b, ∀ x, |(U t).u x - (V t).u x| ≤ D) :
    W.estimate R B C U V A K D W.a W.b := by
  apply hu.parts hv ha (W.estimate R B C U V A K D)
  · intro t _
    simp [estimate,pairing,budget,dist₁]
  · exact fun _ _ _ _ _ _ _ => estimate.add W hr hb hc
  intro r u h h' k f g
  exact W.estimate_piece h h' k hr' f g (fun _ z => h₁ _ (Ioo_subset_Ioo h k z))
    (fun _ z => h₂ _ (Ioo_subset_Ioo h k z)) (fun _ z => h₃ _ (Ioo_subset_Ioo h k z))

end Window
end
end OddSpin.Heat
