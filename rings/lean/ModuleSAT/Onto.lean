module
public import ModuleSAT.Redundancy
public import ModuleSAT.CoreGap

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {f g : Rate G} {r : ℝ}

/-- The maps in a row may be dependent. -/
def FullMaps (w : Marks G F k) :=
  ∀ a, 0 < w a → ∀ i, (⊤ : AddSubgroup G).map (a i) = ⊤

def missing (w : Marks G F k) (μ : Law G) := log (Nat.card F) - gain w μ

theorem missing_nn (w : Marks G F k) (μ : Law G) : 0 ≤ missing w μ :=
  sub_nonneg.mpr (gain_le w μ)

theorem missing_eq (w : Marks G F k) (μ : Law G) :
    missing w μ = w.E (fun a => (iid μ k).E (fun U =>
      log (Nat.card F) - hsize (reach a U))) := by
  simp only [missing,gain,Dist.sub,Dist.const]

theorem FullMaps.full (hw : FullMaps w) (ha : 0 < w a₁) (hi : ⊤ ≤ U i) :
    reach a₁ U = ⊤ := by
  apply top_le_iff.mp
  rw [← hw a₁ ha i]
  exact le_trans (AddSubgroup.map_mono hi) (le_iSup (fun j => (U j).map (a₁ j)) i)

theorem FullMaps.neighbor (hw : FullMaps w) (ha : 0 < w a₁)
    {j : Fin k} (hji : j ≠ i) (hj : ⊤ ≤ U j) : msg a₁ U i = ⊤ := by
  rw [msg,omitAt,hw.full ha (i := j) (by rwa [Function.update_of_ne hji]),AddSubgroup.comap_top]

theorem FullMaps.hazards (hw : FullMaps w) (μ : Law G) :
    ModuleSAT.hazards w ⊤ μ ≤ k * escape ⊤ μ^(k-1) := by
  rw [ModuleSAT.hazards,inbox_charge,← w.const ((k:ℝ) * _)]
  refine on_pos _ fun a ha => ?_
  rw [Dist.sum]
  refine (sum_le_card_nsmul _ _ (escape ⊤ μ^(k-1)) ?_).trans_eq
    (by rw [card_univ,Fintype.card_fin,nsmul_eq_mul])
  intro i _
  have hh := iid_subset μ (fun U => ¬⊤ ≤ U) (univ.erase i)
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at hh
  refine le_trans ?_ hh.le
  exact chance_mono _ fun U hu j hj h => hu (hw.neighbor ha (mem_erase.mp hj).1 h).ge

theorem FullMaps.missing_le (hw : FullMaps w) (μ : Law G) :
    missing w μ ≤ log (Nat.card F) * escape ⊤ μ^k := by
  rw [missing_eq,escape,← iid_every,← w.const (log (Nat.card F) * _)]
  refine on_pos _ fun a ha => ?_
  rw [chance,← Dist.left]
  apply Dist.mono
  intro U
  by_cases hh : ∀ i, ¬⊤ ≤ U i
  · rw [keep hh,mul_one];exact sub_le_self _ (hsize_nonneg _)
  rw [drop hh,mul_zero]
  push Not at hh
  obtain ⟨i,hi⟩ := hh
  rw [hw.full ha hi,hsize_top,sub_self]

theorem FullMaps.discount (hw : FullMaps w) (μ : Law G) :
    firstCost (inbox w μ) ⊤ - charge (inbox w μ) (bill μ) = k * missing w μ := by
  rw [firstCost,inbox_charge,inbox_bill,missing_eq,← Dist.sub,← Dist.left]
  refine eq_on_pos _ fun a ha => ?_
  rw [← Dist.sub,← Dist.left]
  apply Dist.eq
  intro U
  rw [← sum_sub_distrib]
  trans ∑ _i : Fin k, (log (Nat.card F) - hsize (reach a U))
  swap
  · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine sum_congr rfl fun i _ => ?_
  have he := reach_update a U i ⊤
  rw [hw.full ha (i := i) (by rw [Function.update_self]),hsize_top] at he
  linarith

def trialLoss (w : Marks G F k) (t : ℝ) (μ : Law G) :=
  score w t 0 μ - log (Nat.card G) + t * log (Nat.card F)

theorem FullMaps.trialLoss_eq (hw : FullMaps w) (t : ℝ) (μ : Law G) :
    trialLoss w t μ = redundant (inbox w μ) t - (k-1:ℝ) * t * missing w μ := by
  have he := hw.discount μ
  rw [trialLoss,score,redundant,along,hsize_top,update,rates,zero_add]
  unfold missing at he ⊢
  linarith [congrArg (t * ·) he]

theorem FullMaps.trialLoss_le (hw : FullMaps w) (ht : 0 ≤ t)
    (hf : update w t 0 μ = μ) : trialLoss w t μ ≤ t * missing w μ := by
  have he := redundant_coarse (inbox_nn w μ) ht
  rw [update,rates,zero_add] at hf
  rw [hf,hw.discount μ] at he
  rw [hw.trialLoss_eq]
  linarith

end
end ModuleSAT

