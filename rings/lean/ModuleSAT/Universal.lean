module
public import ModuleSAT.Onto

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {f g : Rate G} {r : ℝ}

def xorRate (k : ℕ) (u : ℝ) := k * u^(k-1)

def xorScore (k : ℕ) (t u : ℝ) :=
  t * xorRate k u - lit (xorRate k u) t - (k-1 : ℝ) * t * u^k

def rankLoss (w : Marks G F k) (t : ℝ) :=
  best w t 0 - log (Nat.card G) + t * log (Nat.card F)

theorem xorScore_zero (hk : 2 ≤ k) (t : ℝ) : xorScore k t 0 = 0 := by
  simp [xorScore,lit,xorRate,zero_pow (show k ≠ 0 by omega),
    zero_pow (show k-1 ≠ 0 by omega)]

theorem xorRate_mul (hk : 1 ≤ k) (u : ℝ) : xorRate k u * u = k * u^k := by
  rw [xorRate,mul_assoc,← pow_succ,Nat.sub_add_cancel hk]

theorem FullMaps.lit (hw : FullMaps w) (ht : 0 ≤ t) (hf : update w t 0 μ = μ) :
    escape ⊤ μ ≤ ModuleSAT.lit (xorRate k (escape ⊤ μ)) t := by
  have hh := predict_eq w ht ⊤ μ
  rw [hf] at hh
  conv_lhs => rw [escape_eq ⊤ μ,← hh,predict]
  exact sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_left (hw.hazards μ) ht))) 1

/-- At the escape probability of an improving fixed law, the scalar
    XORSAT potential pays for the entire rank loss. -/
theorem FullMaps.comparison (hw : FullMaps w) (hk : 2 ≤ k) (ht : 0 ≤ t)
    (hf : update w t 0 μ = μ) (hs : 0 < trialLoss w t μ) :
    trialLoss w t μ ≤ log (Nat.card F) * xorScore k t (escape ⊤ μ) := by
  have hn := hs.trans_le (hw.trialLoss_le ht hf)
  have ht' := pos_of_mul_pos_left hn (missing_nn w μ)
  have hd := pos_of_mul_pos_right hn ht
  have hp : 0 < escape ⊤ μ := by
    refine lt_of_le_of_ne (chance_nn μ _) fun h => ?_
    have he := hd.trans_le (hw.missing_le μ)
    rw [← h,zero_pow (show k ≠ 0 by omega),mul_zero] at he
    exact lt_irrefl _ he
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  let r := xorRate k (escape ⊤ μ)
  have hr : 0 < r := mul_pos hk' (pow_pos hp _)
  have h0 := redundancy_bound (inbox_nn w μ) ht' hr (hw.hazards μ)
  have he := hf
  rw [update,rates,zero_add] at he
  rw [he,hw.discount μ] at h0
  have ha : 0 ≤ redundant (inbox w μ) t := by
    rw [hw.trialLoss_eq] at hs
    have hu : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    exact (mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) ht) hd.le).trans (sub_pos.mp hs).le
  have hb := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hw.lit ht hf) hr.le) ha).trans h0
  rw [xorRate_mul (show 1 ≤ k by omega)] at hb
  have hu : trialLoss w t μ * escape ⊤ μ^k ≤ missing w μ * xorScore k t (escape ⊤ μ) := by
    rw [hw.trialLoss_eq,xorScore]
    apply le_of_mul_le_mul_left _ hk'
    dsimp [r] at hb
    linarith
  have hm := pos_of_mul_pos_right ((mul_pos hs (pow_pos hp k)).trans_le hu) hd.le
  apply le_of_mul_le_mul_right _ (pow_pos hp k)
  exact hu.trans ((mul_le_mul_of_nonneg_right (hw.missing_le μ) hm.le).trans_eq (by ring))

theorem FullMaps.universal (hw : FullMaps w) (hk : 2 ≤ k) (ht : 0 ≤ t) :
    ∃ u ∈ Set.Icc (0:ℝ) 1, rankLoss w t ≤ log (Nat.card F) * xorScore k t u := by
  obtain ⟨μ,hf,hb,_⟩ := chosen w ht le_rfl
  rw [rankLoss,← hb]
  rcases le_or_gt (trialLoss w t μ) 0 with hs|hs
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by rw [xorScore_zero hk,mul_zero];exact hs⟩
  exact ⟨escape ⊤ μ,⟨chance_nn _ _,chance_le _ _⟩,hw.comparison hk ht hf hs⟩

end
end ModuleSAT

