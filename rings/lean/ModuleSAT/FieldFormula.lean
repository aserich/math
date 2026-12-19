module
public import ModuleSAT.RootValue

@[expose] public section
namespace ModuleSAT.LargestRoot
open Real Set
noncomputable section

variable {k : ℕ} {a s t u d : ℝ}

/-- The set whose infimum defines the field threshold in (2). -/
def above (k : ℕ) := {d : ℝ | 0 < d ∧
  root k d - d * root k d ^ (k-1) + (1-1/(k:ℝ))*d*root k d ^ k < 0}

def dk (k : ℕ) := sInf (above k)

/-- There is a subsolution with positive crossed score above the threshold.
    This follows from the binary instance of the variational comparison. -/
theorem subsolution (hk : 3 ≤ k) (ht : xorThreshold k < t) :
    ∃ u ∈ Icc (0:ℝ) 1, u ≤ lit (xorRate k u) t ∧ 0 < crossed k t u := by
  let w : Marks (ZMod 2) (ZMod 2) k := point (fun _ => AddMonoidHom.id _)
  have he : Isos w := by
    intro a ha i
    have hh : a = fun _ => AddMonoidHom.id _ := by
      by_contra hn
      rw [show w = point (fun _ => AddMonoidHom.id _) from rfl,point_eq,drop hn] at ha
      exact lt_irrefl _ ha
    rw [hh]
    exact Function.bijective_id
  have hk' : 2 ≤ k := by omega
  have hp := ((xor_positive hk').trans ht).le
  have hr : 0 < rankLoss w t := by
    rw [he.exact hk' hp,Nat.card_zmod,Nat.cast_ofNat]
    exact mul_pos log_two (xor_above hk' ht)
  obtain ⟨μ,hf,hb,_⟩ := chosen w hp le_rfl
  rw [rankLoss,← hb] at hr
  exact ⟨escape ⊤ μ,⟨chance_nn _ _,chance_le _ _⟩,he.full.lit hp hf,
    (he.full.crossed_pos hk hp hf hr).2⟩

theorem lit_eq (k : ℕ) (u t : ℝ) :
    lit (xorRate k u) t = 1 - exp (-(k*t)*u^(k-1)) := by
  unfold lit xorRate
  ring_nf

theorem root_test (hk : 3 ≤ k) (ht : 0 < t) :
    k*t ∈ above k ↔ 0 < xorScore k t (root k (k*t)) := by
  have kp : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have hd := mul_pos kp ht
  have hf := (greatest (by omega : 2 ≤ k) hd.le).2.1
  simp only [above,Set.mem_ofPred_eq,hd,true_and,xorScore]
  rw [lit_eq,← hf,xorRate]
  have he : (1-1/(k:ℝ))*(k*t) = (k-1:ℝ)*t := by field_simp
  rw [he]
  constructor <;> intro h <;> linarith

theorem root_positive (hk : 3 ≤ k) (ht : xorThreshold k < t) :
    k*t ∈ above k := by
  have hk' : 2 ≤ k := by omega
  have kp : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have h0 := (xor_positive hk').trans ht
  have hd := mul_pos kp h0
  obtain ⟨u,hu,hl,hc⟩ := subsolution hk ht
  rw [lit_eq] at hl
  obtain ⟨_,hf,hm⟩ := greatest hk' hd.le
  let v := root k (k*t)
  have hs : 0 ≤ t * xorRate k u :=
    mul_nonneg h0.le (mul_nonneg kp.le (pow_nonneg hu.1 _))
  have he : t * xorRate k u ≤ t * xorRate k v :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hu.1 (hm u hu hl) _) kp.le) h0.le
  have hp := positive_tail hs he (show 0 < value k (t * xorRate k u) by
    rw [crossed_eq];exact mul_pos kp hc)
  rw [crossed_eq] at hp
  have hv := pos_of_mul_pos_right hp kp.le
  have hh : lit (xorRate k v) t = v := (lit_eq _ _ _).trans hf.symm
  rw [crossed,hh] at hv
  rw [root_test hk h0]
  change 0 < xorScore k t v
  rw [xorScore,hh,show v^k = v^(k-1)*v by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ k)]]
  linarith

theorem below_root (hk : 3 ≤ k) (ht : 0 < t) (hs : t ≤ xorThreshold k) :
    k*t ∉ above k := by
  have hk' : 2 ≤ k := by omega
  have kp : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  intro h
  have hu := (greatest hk' (mul_pos kp ht).le).1
  have hp := (root_test hk ht).mp h
  let u := root k (k*t)
  have he (s : ℝ) : TwoForm.gap k 0 s u = xorScore k s u := by
    simp only [TwoForm.gap,xorScore,lit,zero_mul,neg_zero,exp_zero,sub_zero,one_mul]
    ring
  have hh : xorScore k (xorThreshold k) u ≤ 0 := (xor_mem hk').2 _ hu
  rcases hs.eq_or_lt with rfl|hs
  · exact hp.not_ge hh
  have hn : 0 < u := lt_of_le_of_ne hu.1 fun hz => hp.ne
    ((xorScore_zero hk' t).symm.trans (congrArg (xorScore k t) hz))
  rw [← he] at hh
  exact hp.not_ge ((TwoForm.gap_strict hk' hn ht hs hh).le.trans_eq' (he t))

theorem identity (hk : 3 ≤ k) : dk k = k * Statement.binaryThreshold k := by
  have kp : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have hk' : 2 ≤ k := by omega
  have he : above k = Ioi (k*xorThreshold k) := by
    ext d
    rw [mem_Ioi]
    by_cases hd : 0 < d
    · have h := div_pos hd kp
      rw [mul_comm (k:ℝ),← lt_div_iff₀ kp]
      constructor
      · intro hh
        by_contra! hle
        exact below_root hk h hle (by rwa [mul_div_cancel₀ _ kp.ne'])
      intro hh
      simpa only [mul_div_cancel₀ _ kp.ne'] using root_positive hk hh
    exact iff_of_false (fun h => hd h.1) (fun h => hd ((mul_pos kp (xor_positive hk')).trans h))
  rw [dk,he,csInf_Ioi,Statement.binary_eq hk']

end
end ModuleSAT.LargestRoot
