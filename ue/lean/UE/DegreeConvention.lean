module
public import UE.Bracket

@[expose] public section
open UE UE.Statement Real
noncomputable section
namespace UE.Predicate

def solutionsAt (k : ℕ) (d : ℝ) :=
  {p : ℝ | p ∈ Set.Icc (0:ℝ) 1 ∧ p = 1 - exp (-(d*p^(k-1)))}

def gmTest (k : ℕ) (d p : ℝ) := p - d*p^(k-1) + (1-1/(k:ℝ))*d*p^k

def degrees (k : ℕ) := {d : ℝ | 0 < d ∧
  ∃ p, IsGreatest (solutionsAt k d) p ∧ gmTest k d p < 0}

variable {k : ℕ} {d z p y : ℝ}

theorem degree_eq (hk : 3 ≤ k) (hy : 0 < y)
    (hy' : y = d * survival y ^ (k-1)) : (k:ℝ)*g k y = d := by
  have ht := (surv hy).1
  have hkp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  change (k:ℝ)*(y / (k*survival y^(k-1))) = d
  rw [← mul_div_assoc,div_eq_iff (by positivity)]
  linear_combination (k:ℝ)*hy'

theorem test_sign (hk : 3 ≤ k) (hz : 0 < z) (he : truncMean z = k)
    (hy : 0 < y) (hy' : y = d * survival y ^ (k-1)) :
    gmTest k d (survival y) < 0 ↔ z < y := by
  have hkp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have heq : (k:ℝ)*gmTest k d (survival y) =
      ((k:ℝ) - truncMean y)*price (survival y) := by
    rw [sub_mul, trunc_price hy,price_surv,gmTest,← hy',
        show survival y ^ k = survival y ^ (k-1) * survival y by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)],
        mul_assoc _ d,← mul_assoc d,← hy',survival]
    field_simp
    ring
  rw [← mul_lt_mul_iff_right₀ hkp,mul_zero,heq]
  conv_lhs => rhs; rw [← zero_mul (price (survival y))]
  rw [mul_lt_mul_iff_left₀ (price_pos hy),sub_neg,← he]
  exact trunc_inc.lt_iff_lt hz hy

theorem degree_criterion (hk : 3 ≤ k) (hz : 0 < z) (he : truncMean z = k) :
    d ∈ degrees k ↔ (k:ℝ)*g k z < d := by
  have hkp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hmono := density_inc hk (show UpperBranch k z from ⟨hz,he.ge⟩)
  constructor
  · rintro ⟨hd,p,⟨⟨hp,hp'⟩,_⟩,ht⟩
    have hpp : 0 < p := hp.1.lt_of_ne (by
      rintro rfl
      simp [gmTest,zero_pow (show k-1 ≠ 0 by omega),zero_pow (show k ≠ 0 by omega)] at ht)
    let y := d*p^(k-1)
    have hy : 0 < y := by unfold y; positivity
    change p = survival y at hp'
    have hye : y = d * survival y^(k-1) := by rw [← hp']
    rw [hp',test_sign hk hz he hy hye] at ht
    exact (mul_lt_mul_of_pos_left (hmono (show z ∈ Set.Ici z by simp) ht.le ht) hkp).trans_eq
      (degree_eq hk hy hye)
  · intro hd
    have h0 := (mul_pos hkp (density_pos (by omega : 0 < k) hz)).trans hd
    obtain ⟨y,⟨hy,hg⟩,_⟩ := upper_exists hk hz he
      (show density k z < d/k from (lt_div_iff₀' hkp).mpr hd)
    have hyp := hz.trans hy
    have hs := surv hyp
    have hye : y = d * survival y^(k-1) := by
      have hs' := hs.1
      unfold density at hg
      rw [div_eq_iff (by positivity)] at hg
      refine hg.trans ?_
      field_simp
    refine ⟨h0,survival y,⟨⟨⟨hs.1.le,hs.2.le⟩,?_⟩,?_⟩,(test_sign hk hz he hyp hye).mpr hy⟩
    · exact congrArg survival hye
    · rintro p ⟨_,hp⟩
      change p = survival (d*p^(k-1)) at hp
      by_contra! h
      have lt : y < d*p^(k-1) := surv_inc.lt_iff_lt.mp (h.trans_eq hp)
      have hd' := degree_eq (d:=d) hk (hyp.trans lt) (by rw [← hp])
      exact (mul_lt_mul_of_pos_left (hmono hy.le (hy.trans lt).le lt) hkp).ne
        ((degree_eq hk hyp hye).trans hd'.symm)

theorem gao_morrison (hk : 3 ≤ k) (hz : 0 < z) (he : truncMean z = k) :
    sInf (degrees k) = (k:ℝ)*g k z := by
  have h : degrees k = Set.Ioi ((k:ℝ)*g k z) :=
    Set.ext fun _ => degree_criterion hk hz he
  rw [h,csInf_Ioi]
end UE.Predicate
