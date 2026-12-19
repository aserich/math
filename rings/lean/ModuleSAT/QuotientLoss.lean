module
public import ModuleSAT.Scalar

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

theorem quotient_size (H : AddSubgroup F) :
    log (Nat.card (F ⧸ H)) = log (Nat.card F) - hsize H := by
  have he := image_cost ⊤ (QuotientAddGroup.mk' H)
  rw [AddSubgroup.map_top_of_surjective _ (QuotientAddGroup.mk'_surjective H),
    QuotientAddGroup.ker_mk',cost,top_inf_eq,hsize_top,hsize_top] at he
  exact he

theorem rankLoss_nn (w : Marks G F k) (ht : 0 ≤ t) : 0 ≤ rankLoss w t := by
  have he := best_lower w ht le_rfl
  rw [site_zero,point_E,hsize_top] at he
  rw [rankLoss];linarith

theorem pressure_eq (w : Marks G F k) (H : AddSubgroup F) (t : ℝ) :
    pressure w H t = rankLoss w t - rankLoss (quotientLaw w H) t := by
  rw [pressure,rankLoss,rankLoss,quotient_size];ring

theorem pressure_top (w : Marks G F k) (ht : 0 ≤ t) :
    pressure w ⊤ t = rankLoss w t := by
  have hn := rankLoss_nn (quotientLaw w ⊤) ht
  have hu := best_le (quotientLaw w ⊤) ht le_rfl
  rw [pressure_eq]
  unfold rankLoss
  rw [quotient_size,hsize_top]
  rw [rankLoss,quotient_size,hsize_top] at hn
  linarith

theorem FullMaps.quotient (hw : FullMaps w) (H : AddSubgroup F) :
    FullMaps (quotientLaw w H) := by
  intro a ha i
  obtain ⟨b,hb,rfl⟩ := image_pos.mp ha
  change AddSubgroup.map ((QuotientAddGroup.mk' H).comp (b i)) ⊤ = _
  rw [← AddSubgroup.map_map,hw _ hb,AddSubgroup.map_top_of_surjective _
    (QuotientAddGroup.mk'_surjective H)]

theorem Isos.lower (hw : Isos w) (hk : 2 ≤ k) (ht : 0 ≤ t) (H : AddSubgroup F) :
    hsize H * xorLoss k t ≤ pressure w H t := by
  have he := (hw.full.quotient H).bound hk ht
  rw [quotient_size] at he
  rw [pressure_eq,hw.exact hk ht]
  linarith

theorem FullMaps.upper (hw : FullMaps w) (hk : 2 ≤ k) (ht : 0 ≤ t) (H : AddSubgroup F) :
    pressure w H t ≤ log (Nat.card F) * xorLoss k t := by
  rw [pressure_eq]
  exact (sub_le_self _ (rankLoss_nn _ ht)).trans (hw.bound hk ht)

theorem Isos.zero_iff (hw : Isos w) (hk : 2 ≤ k) (ht : 0 ≤ t) (hH : H ≠ ⊥) :
    pressure w H t = 0 ↔ xorLoss k t = 0 := by
  have hh : 0 < hsize H := by
    have hh := hsize_gap (bot_lt_iff_ne_bot.mpr hH)
    rw [hsize_bot,sub_zero] at hh
    exact log_two.trans_le hh
  constructor
  · intro he
    exact le_antisymm (le_of_mul_le_mul_left (by rw [mul_zero,← he];exact hw.lower hk ht H) hh)
      (xorLoss_nn hk _)
  intro he
  exact le_antisymm ((hw.full.upper hk ht H).trans_eq (by rw [he,mul_zero])) (pressure_nn _ _ ht)

end
end ModuleSAT

