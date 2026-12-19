module
public import ModuleSAT.TwoPotential

@[expose] public section
namespace ModuleSAT.LargestRoot
open Real Set
noncomputable section

variable {k : ℕ} {a s t u d : ℝ}

/-- The stationary value multiplied by k, parametrized by the incoming mean. -/
def value (k : ℕ) (s : ℝ) := s - k + (k + (k-1:ℝ)*s) * exp (-s)
def slope (k : ℕ) (s : ℝ) := 1 - (1 + (k-1:ℝ)*s) * exp (-s)

theorem slope_eq (k : ℕ) (s : ℝ) : HasDerivAt (value k) (slope k s) s := by
  have hid := hasDerivAt_id' s
  exact ((hid.sub_const (k:ℝ)).add
    (((hid.const_mul (k-1:ℝ)).const_add (k:ℝ)).mul hid.fun_neg.exp)).congr_deriv
    (by unfold slope;ring)

theorem positive_slope (k : ℕ) (s : ℝ) :
    0 < slope k s ↔ 1 + (k-1:ℝ)*s < exp s := by
  rw [slope,sub_pos,exp_neg,← div_eq_mul_inv,div_lt_iff₀ (exp_pos s),one_mul]

theorem increasing (ha : 0 < a) (hs : a < s) (h : 0 < slope k a) :
    0 < slope k s := by
  rw [positive_slope] at h ⊢
  have he := TwoForm.exp_chord (by norm_num : (-1:ℝ) ≠ 0) ha hs
  simp only [neg_one_mul,neg_neg] at he
  apply lt_of_mul_lt_mul_left _ ha.le
  linarith [mul_lt_mul_of_pos_left h (ha.trans hs)]

theorem positive_tail (hs : 0 ≤ s) (ht : s ≤ t) (h : 0 < value k s) : 0 < value k t := by
  have hz : value k 0 = 0 := by simp [value]
  rcases hs.eq_or_lt with he|hs
  · rw [← he,hz] at h;exact (lt_irrefl _ h).elim
  rcases ht.eq_or_lt with rfl|ht
  · exact h
  have hc : Continuous (value k) := by unfold value;fun_prop
  obtain ⟨a,ha,he⟩ := exists_hasDerivAt_eq_slope (value k) (slope k)
    hs hc.continuousOn (fun s _ => slope_eq _ s)
  rw [hz,sub_zero,sub_zero] at he
  obtain ⟨b,hb,hf⟩ := exists_hasDerivAt_eq_slope (value k) (slope k)
    ht hc.continuousOn (fun s _ => slope_eq _ s)
  have hp := increasing ha.1 (ha.2.trans hb.1) (show 0 < slope k a by rw [he];exact div_pos h hs)
  rw [hf] at hp
  rw [lt_div_iff₀ (sub_pos.mpr ht),zero_mul] at hp
  exact h.trans (sub_pos.mp hp)

theorem crossed_eq (k : ℕ) (t u : ℝ) :
    value k (t * xorRate k u) = k * crossed k t u := by
  unfold value crossed lit xorRate
  ring

def root (k : ℕ) (d : ℝ) :=
  sSup {x ∈ Icc (0:ℝ) 1 | x = 1 - exp (-d*x^(k-1))}

theorem greatest (hk : 2 ≤ k) (hd : 0 ≤ d) :
    root k d ∈ Icc (0:ℝ) 1 ∧ root k d = 1 - exp (-d*(root k d)^(k-1)) ∧
    ∀ x ∈ Icc (0:ℝ) 1, x ≤ 1 - exp (-d*x^(k-1)) → x ≤ root k d := by
  let f (x : ℝ) := 1 - exp (-d*x^(k-1))
  let S := {x ∈ Icc (0:ℝ) 1 | x ≤ f x}
  have hc : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_id (by unfold f;fun_prop))
  have hb : BddAbove S := ⟨1,fun _ h => h.1.2⟩
  have hn : (0:ℝ) ∈ S := ⟨⟨le_rfl,zero_le_one⟩,by simp [f,zero_pow (show k-1 ≠ 0 by omega)]⟩
  let x := sSup S
  have hx : x ∈ S := hc.csSup_mem ⟨_,hn⟩ hb
  have hfx : f x ∈ S := by
    refine ⟨⟨hx.1.1.trans hx.2,sub_le_self _ (exp_pos _).le⟩,?_⟩
    exact sub_le_sub_left (exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (pow_le_pow_left₀ hx.1.1 hx.2 _) (neg_nonpos.mpr hd))) _
  have he := le_antisymm hx.2 (le_csSup hb hfx)
  have hh : IsGreatest {y ∈ Icc (0:ℝ) 1 | y = f y} x :=
    ⟨⟨hx.1,he⟩,fun y hy => le_csSup hb ⟨hy.1,hy.2.le⟩⟩
  rw [show root k d = x from hh.csSup_eq]
  exact ⟨hx.1,he,fun _ hy hy' => le_csSup hb ⟨hy,hy'⟩⟩

end
end ModuleSAT.LargestRoot
