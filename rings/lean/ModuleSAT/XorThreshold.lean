module
public import ModuleSAT.Shared

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {M N D R : ℕ → ℕ} {u' v' : ℕ → ℝ}
  {f g : Law G → ℝ}
  {H J : AddSubgroup F}
  {p : Dist (G →+ F)} {K : AddSubgroup G} {α β : G →+ F}

def xorBand (k : ℕ) := {t : ℝ | 0 ≤ t ∧ ∀ u ∈ Set.Icc (0:ℝ) 1, xorScore k t u ≤ 0}
def xorThreshold (k : ℕ) := sSup (xorBand k)

theorem xor_closed (k : ℕ) : IsClosed (xorBand k) := by
  simp only [xorBand,Set.ofPred_and,Set.ofPred_forall]
  refine isClosed_Ici.inter (isClosed_iInter (fun u => isClosed_iInter (fun _ =>
    isClosed_le ?_ continuous_const)))
  unfold xorScore lit xorRate;fun_prop

theorem xor_succ (k : ℕ) (t : ℝ) : xorScore k t 1 = t-1 + exp (-(t*k)) := by
  simp only [xorScore,xorRate,one_pow,mul_one,lit]
  ring

theorem xor_lt (h : t ∈ xorBand k) : t < 1 := by
  have he := h.2 1 ⟨zero_le_one,le_rfl⟩
  rw [xor_succ] at he
  linarith [Real.exp_pos (-(t*k))]

theorem xor_bounded (k : ℕ) : BddAbove (xorBand k) := ⟨1,fun _ h => (xor_lt h).le⟩

theorem xor_small (hk : 2 ≤ k) (ht : 0 ≤ t) (ha : t * k^2 ≤ (1:ℝ)) :
    t ∈ xorBand k := by
  refine ⟨ht,fun u hu => ?_⟩
  have he := (abs_le.mp (exp_quad (show 0 ≤ t * xorRate k u from mul_nonneg ht
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu.1 _))))).1
  have hc : (t * xorRate k u)^2 ≤ (k-1:ℝ) * t * u^k := by
    have hh : t * (k:ℝ)^2 ≤ (k:ℝ)-1 := by
      have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hb := mul_le_mul hh (pow_le_pow_of_le_one hu.1 hu.2
      (show k ≤ (k-1)*2 by omega)) (pow_nonneg hu.1 _) (by
        have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
        linarith)
    rw [pow_mul] at hb
    rw [xorRate]
    linarith [mul_le_mul_of_nonneg_left hb ht]
  rw [xorScore,lit]
  linarith

theorem xor_positive (hk : 2 ≤ k) : 0 < xorThreshold k := by
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  refine lt_of_lt_of_le (show (0:ℝ) < ((k:ℝ)^2)⁻¹ by positivity)
    (le_csSup (xor_bounded k) (xor_small hk (by positivity) ?_))
  rw [inv_mul_cancel₀ (by positivity)]

theorem xor_mem (hk : 2 ≤ k) : xorThreshold k ∈ xorBand k :=
  (xor_closed k).csSup_mem ⟨0,xor_small hk le_rfl (by simp)⟩ (xor_bounded k)

theorem xor_test (hk : 2 ≤ k) (ht : 0 ≤ t) : t ∈ xorBand k ↔ xorLoss k t = 0 := by
  constructor
  · intro h
    obtain ⟨u,hu,he⟩ := (xor_best k t).1
    exact le_antisymm (he ▸ h.2 u hu) (xorLoss_nn hk _)
  exact fun h => ⟨ht,fun _ hu => ((xor_best k t).2 ⟨_,hu,rfl⟩).trans_eq h⟩

theorem xor_first (hk : 2 ≤ k) : xorLoss k (xorThreshold k) = 0 :=
  (xor_test hk (xor_positive hk).le).mp (xor_mem hk)

theorem xor_above (hk : 2 ≤ k) (h : xorThreshold k < t) : 0 < xorLoss k t := by
  refine (xorLoss_nn hk _).lt_of_ne fun he => h.not_ge ?_
  exact le_csSup (xor_bounded k) ((xor_test hk ((xor_positive hk).trans h).le).mpr he.symm)

end
end ModuleSAT

