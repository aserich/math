module
public import ModuleSAT.AtEdge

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

theorem atom_zero {X : Type} [Fintype X] {P : Dist X} {g : X → ℝ} {a : X}
    (hn : ∀ i, 0 < P i → 0 ≤ g i) (hz : P.E g = 0) (ha : 0 < P a) : g a = 0 := by
  apply le_antisymm _ (hn _ ha)
  have he : P a * g a ≤ P.E g := by
    refine single_le_sum (f := fun i => P i * g i) ?_ (mem_univ a)
    intro i _
    rcases (P.nn i).eq_or_lt with h|h
    · simp [← h]
    exact mul_nonneg h.le (hn _ h)
  exact nonpos_of_mul_nonpos_right (he.trans_eq hz) ha

def idle (a : Mark G F k) (U : Fin k → AddSubgroup G) (i : Fin k) :=
  mask (∀ j ∈ univ.erase i, ¬⊤ ≤ U j) - hit ⊤ (msg a U i)

theorem FullMaps.idle_nn (hw : FullMaps w) (ha : 0 < w a₁)
    (U : Fin k → AddSubgroup G) (i : Fin k) : 0 ≤ idle a₁ U i :=
  sub_nonneg.mpr (mask_mono fun hu _j hj h => hu (hw.neighbor ha (mem_erase.mp hj).1 h).ge)

theorem idle_avg (w : Marks G F k) (μ : Law G) :
    w.E (fun a => (iid μ k).E (fun U => ∑ i, idle a U i)) =
      xorRate k (escape ⊤ μ) - hazards w ⊤ μ := by
  simp only [idle,sum_sub_distrib,Dist.sub,hazards,inbox_charge]
  congr 1
  rw [← w.const (xorRate k (escape ⊤ μ))]
  apply Dist.eq
  intro a
  rw [Dist.sum]
  trans ∑ _i : Fin k, escape ⊤ μ^(k-1)
  swap
  · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,xorRate]
  refine sum_congr rfl fun i _ => ?_
  have hh := iid_subset μ (fun U => ¬⊤ ≤ U) (univ.erase i)
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at hh
  exact hh

theorem FullMaps.proper_msg (hw : FullMaps w) (he : ModuleSAT.hazards w ⊤ μ =
    xorRate k (escape ⊤ μ)) (ha : 0 < w a₁) (hK : 0 < μ K) (hn : K ≠ ⊤)
    (i : Fin k) : msg a₁ (fun _ => K) i ≠ ⊤ := by
  have hh := idle_avg w μ
  rw [he,sub_self] at hh
  have hz := atom_zero (fun a ha => Dist.nonneg _ fun U => sum_nonneg fun j _ =>
    hw.idle_nn ha U j) hh ha
  have hu := atom_zero (fun U _ => sum_nonneg fun j _ => hw.idle_nn ha U j)
    hz ((iid_positive (v := fun _ : Fin k => K)).mpr (fun _ => hK))
  have hl := (single_le_sum (f := fun j => idle a₁ (fun _ => K) j)
    (fun j _ => hw.idle_nn ha _ j) (mem_univ i)).trans_eq hu
  intro hm
  simp [idle,hm,hit,mask,hn] at hl
  exact one_pos.not_ge hl

theorem fixed_msg (ht : 0 < t) (hf : update w t 0 μ = μ)
    (ha : 0 < w a₁) (hK : 0 < μ K) (i : Fin k) : 0 < μ (msg a₁ (fun _ => K) i) := by
  have he := incoming_positive ha ((iid_positive (v := fun _ : Fin k => K)).mpr
    (fun _ => hK)) i
  rw [← hf]
  apply single_site
  simpa only [rates,zero_add,Pi.smul_apply,smul_eq_mul] using mul_pos ht he

end
end ModuleSAT

