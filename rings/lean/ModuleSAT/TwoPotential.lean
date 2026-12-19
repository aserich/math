module
public import ModuleSAT.TwoLoss

@[expose] public section
namespace ModuleSAT.TwoForm
open Real Finset Filter Topology
noncomputable section

variable {k : ℕ} {a s t u ρ : ℝ}

/-- The incidence-density normalization of Gao and Morrison, Theorem 1.12. -/
def phi (k : ℕ) (ρ d u : ℝ) :=
  exp (-ρ*d*u^(k-1)) + exp (-(1-ρ)*d*u^(k-1)) -
    d*(1-1/(k:ℝ))*u^k + d*u^(k-1) - d/k

def band (k : ℕ) (ρ : ℝ) :=
  {d : ℝ | 0 < d ∧ ∀ u ∈ Set.Ioc (0:ℝ) 1, phi k ρ d u < phi k ρ d 0}

def cutoff (k : ℕ) (ρ : ℝ) := sSup (band k ρ)

theorem gap_phi (hk : 2 ≤ k) (ρ t u : ℝ) :
    gap k ρ t u = phi k ρ (k*t) u - phi k ρ (k*t) 0 := by
  have hn : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  simp only [gap,phi,xorRate,zero_pow (show k-1 ≠ 0 by omega),
    zero_pow (show k ≠ 0 by omega),mul_zero,exp_zero]
  rw [show -(ρ*(t*(k*u^(k-1)))) = -ρ*(k*t)*u^(k-1) by ring,
      show -((1-ρ)*(t*(k*u^(k-1)))) = -(1-ρ)*(k*t)*u^(k-1) by ring]
  field_simp
  ring

theorem exp_chord (ha : a ≠ 0) (ht : 0 < t) (hs : t < s) :
    s*(exp (-(a*t))-1) < t*(exp (-(a*s))-1) := by
  have h := mul_lt_mul_of_pos_left (Real.add_one_lt_exp (mul_ne_zero ha ht.ne'))
    (exp_pos (-(a*t)))
  rw [← exp_add,neg_add_cancel,exp_zero] at h
  have h' := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a*t-a*s)) (exp_pos (-(a*t))).le
  rw [← exp_add,show -(a*t)+(a*t-a*s) = -(a*s) by ring] at h'
  linarith [mul_lt_mul_of_pos_left h (sub_pos.mpr hs),mul_le_mul_of_nonneg_left h' ht.le]

theorem exp_weak (a : ℝ) (ht : 0 < t) (hs : t < s) :
    s*(exp (-(a*t))-1) ≤ t*(exp (-(a*s))-1) := by
  by_cases ha : a = 0
  · simp [ha]
  exact (exp_chord ha ht hs).le

theorem gap_strict (hk : 2 ≤ k) (hu : 0 < u) (ht : 0 < t) (hs : t < s)
    (h : gap k ρ s u ≤ 0) : gap k ρ t u < 0 := by
  have h0 : xorRate k u ≠ 0 :=
    (mul_pos (by exact_mod_cast (show 0 < k by omega) : (0:ℝ)<k) (pow_pos hu _)).ne'
  let r := xorRate k u
  have hh : s*(exp (-(ρ*r*t))-1) + s*(exp (-((1-ρ)*r*t))-1) <
      t*(exp (-(ρ*r*s))-1) + t*(exp (-((1-ρ)*r*s))-1) := by
    by_cases hz : ρ = 0
    · exact add_lt_add_of_le_of_lt (exp_weak _ ht hs)
        (exp_chord (mul_ne_zero (by simp [hz]) h0) ht hs)
    exact add_lt_add_of_lt_of_le (exp_chord (mul_ne_zero hz h0) ht hs) (exp_weak _ ht hs)
  rw [show ρ*r*t = ρ*(t*r) by ring, show (1-ρ)*r*t = (1-ρ)*(t*r) by ring,
      show ρ*r*s = ρ*(s*r) by ring, show (1-ρ)*r*s = (1-ρ)*(s*r) by ring] at hh
  apply neg_of_mul_neg_right _ (ht.trans hs).le
  dsimp only [r] at hh
  unfold gap at h ⊢
  linarith [mul_nonpos_of_nonneg_of_nonpos ht.le h]

variable {F : Type} [AddCommGroup F] [Fintype F] [Nontrivial F] {q : Dist F}

theorem scalar.formula (h : scalar F) (hr : ρ ∈ Set.Icc (0:ℝ) 1)
    (hq : varied q) (hk : 3 ≤ k) :
    cutoff k ρ = k * critical (pair F hr) q k := by
  let c := critical (pair F hr) q k
  have hc := hq.nonzero (pair F hr) k
  have h0 : 0 < c := (critical_positive hc hk).mpr ((pair_onto hr).linear q k)
  have hk' : 2 ≤ k := by omega
  have kp : (0:ℝ)<k := by exact_mod_cast (show 0 < k by omega)
  have hup : ∀ d ∈ band k ρ, d ≤ k*c := by
    rintro d ⟨hd,hb⟩
    rw [mul_comm,← div_le_iff₀ kp]
    apply le_csSup (rates_bounded hc)
    rw [h.feasible hq hr (div_pos hd kp).le]
    intro u hu
    rw [gap_phi hk',mul_div_cancel₀ _ kp.ne']
    rcases hu.1.eq_or_lt with he|he
    · rw [← he,sub_self]
    exact sub_nonpos.mpr (hb _ ⟨he,hu.2⟩).le
  have hlo : ∀ d ∈ Set.Ioo 0 (k*c), d ∈ band k ρ := by
    rintro d ⟨hd,hb⟩
    have hs : d/k < c := (div_lt_iff₀ kp).mpr (by rw [mul_comm];exact hb)
    refine ⟨hd,fun u hu => ?_⟩
    have he := gap_strict hk' hu.1 (div_pos hd kp) hs
      ((h.feasible hq hr h0.le k).mp (critical_mem hc) u ⟨hu.1.le,hu.2⟩)
    rwa [gap_phi hk',mul_div_cancel₀ _ kp.ne',sub_neg] at he
  obtain ⟨d,h1,h2⟩ := exists_between (mul_pos kp h0)
  have hd := hlo d ⟨h1,h2⟩
  apply le_antisymm (csSup_le ⟨d,hd⟩ hup)
  have hb : BddAbove (band k ρ) := ⟨_,fun x hx => hup x hx⟩
  apply le_of_not_gt
  intro hn
  obtain ⟨e,he,he'⟩ := exists_between hn
  exact he.not_ge (le_csSup hb (hlo e ⟨h1.trans_le ((le_csSup hb hd).trans he.le),he'⟩))

end
end ModuleSAT.TwoForm
