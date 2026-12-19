module
public import ModuleSAT.Obstruction
public import ModuleSAT.Grid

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

def escape (K : AddSubgroup G) (μ : Law G) := chance μ (fun U => ¬ K ≤ U)

theorem escape_eq (K : AddSubgroup G) (μ : Law G) : escape K μ = 1 - alive K μ :=
  chance_not μ (fun U => K ≤ U)

theorem escape_zero (K : AddSubgroup G) (μ : Law G) :
    escape K μ = 0 ↔ ∀ U, 0 < μ U → K ≤ U := by
  rw [show escape K μ = 0 ↔ ¬ 0 < escape K μ from
    ⟨fun h => h.not_gt,fun h => le_antisymm (not_lt.mp h) (chance_nn _ _)⟩,escape,chance_pos]
  push Not
  rfl

theorem Common.neighbors (hc : Common p K J) (ha : 0 < iid p k a₁)
    {j : Fin k} (hji : j ≠ i) (hj : K ≤ U j) : K ≤ msg a₁ U i := by
  rw [msg,← AddSubgroup.map_le_iff_le_comap,hc _ (iid_positive.mp ha i),
    ← hc _ (iid_positive.mp ha j)]
  refine le_trans (AddSubgroup.map_mono hj) ?_
  unfold omitAt reach
  refine le_trans ?_ (le_iSup _ j)
  rw [Function.update_of_ne hji]

theorem Common.hazards (hc : Common p K J) (μ : Law G) (k : ℕ) :
    ModuleSAT.hazards (iid p k) K μ ≤ k * escape K μ^(k-1) := by
  rw [ModuleSAT.hazards,inbox_charge,← (iid p k).const ((k:ℝ) * _)]
  refine on_pos _ fun a ha => ?_
  rw [Dist.sum]
  refine (sum_le_card_nsmul _ _ (escape K μ^(k-1)) ?_).trans_eq
    (by rw [card_univ,Fintype.card_fin,nsmul_eq_mul])
  intro i _
  have hh := iid_subset μ (fun U => ¬K ≤ U) (univ.erase i)
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at hh
  refine le_trans ?_ hh.le
  exact chance_mono _ fun U hu j hj h => hu (hc.neighbors ha (mem_erase.mp hj).1 h)

theorem Common.core (hc : Common p K J) (ht : 0 ≤ t) (hf : update (iid p k) t 0 μ = μ) :
    escape K μ ≤ 1 - exp (-(t*k*escape K μ^(k-1))) := by
  have hh := predict_eq (iid p k) ht K μ
  rw [hf] at hh
  conv_lhs => rw [escape_eq K μ,← hh,predict]
  exact sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg (by
    rw [mul_assoc];exact mul_le_mul_of_nonneg_left (hc.hazards μ k) ht))) 1

theorem Common.emergence (hc : Common p K J) (hk : 3 ≤ k)
    (ht : 0 ≤ t) (hf : update (iid p k) t 0 μ = μ)
    (hp : 0 < escape K μ) : 1 ≤ t*k * escape K μ := by
  have he := hc.core ht hf
  have hb : escape K μ ≤ 1 := chance_le _ _
  have hu : escape K μ ≤ t*k * escape K μ^(k-1) := by
    linarith [Real.one_sub_le_exp_neg (t*k * escape K μ^(k-1))]
  have hh := hu.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le hb
    (show 2 ≤ k-1 by omega)) (mul_nonneg ht (Nat.cast_nonneg _)))
  rw [sq,← mul_assoc] at hh
  exact le_of_mul_le_mul_right (by rw [one_mul];exact hh) hp

end
end ModuleSAT

