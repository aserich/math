module
public import ModuleSAT.Component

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

theorem cost_union (U V C : AddSubgroup G) : cost (U ⊔ V) C ≤ cost U C + cost V C := by
  have he := cost_anti U (le_sup_right : C ≤ V ⊔ C)
  rw [← sup_cost] at he
  rw [← sup_cost,← sup_cost V C,sup_assoc]
  linarith

omit [Finite F] in
theorem box_join (H J : AddSubgroup F) (m : ℕ) :
    box (Fin m) (H ⊔ J) ≤ box (Fin m) H ⊔ box (Fin m) J := by
  intro x hx
  choose y hy z hz he using fun i => AddSubgroup.mem_sup.mp (mem_box.mp hx i)
  exact AddSubgroup.mem_sup.mpr ⟨y,mem_box.mpr hy,z,mem_box.mpr hz,funext he⟩

theorem pressure_pool (w : Marks G F k) (H J : AddSubgroup F) (ht : 0 ≤ t) :
    pressure w (H ⊔ J) t ≤ pressure w H t + pressure w J t := by
  have he := count_density ht
  apply le_of_tendsto_of_tendsto (deficit_mean _ _ he)
    ((deficit_mean w H he).add (deficit_mean w J he))
  refine Eventually.of_forall fun n => ?_
  dsimp only
  rw [← add_div,← Dist.add]
  refine div_le_div_of_nonneg_right (Dist.mono _ fun Z => ?_) (by positivity)
  rw [deficit_cost,deficit_cost,deficit_cost]
  exact (cost_mono (box_join _ _ _) _).trans (cost_union _ _ _)

theorem pressure_sub (w : Marks G F k) (ht : 0 ≤ t) (h : H ≤ J) :
    pressure w H t ≤ pressure w J t := by
  apply le_of_tendsto_of_tendsto (deficit_mean _ _ (count_density ht))
    (deficit_mean _ _ (count_density ht))
  refine Eventually.of_forall fun n => div_le_div_of_nonneg_right
    (Dist.mono _ fun Z => ?_) (by positivity)
  rw [deficit_cost,deficit_cost]
  exact cost_mono (fun _ hx => mem_box.mpr fun i => h (mem_box.mp hx i)) _

theorem FullMaps.project (hw : FullMaps w) (hk : 2 ≤ k) (ht : 0 ≤ t)
    (he : rankLoss (quotientLaw w J) t = log (Nat.card (F ⧸ J)) * xorLoss k t)
    (H : AddSubgroup F) :
    cost H J * xorLoss k t ≤ pressure w H t := by
  have hp := pressure_pool w H J ht
  rw [pressure_eq w (H ⊔ J),pressure_eq w J,he,quotient_size] at hp
  have hb := (hw.quotient (H ⊔ J)).bound hk ht
  rw [quotient_size] at hb
  rw [← sup_cost]
  linarith

theorem FullMaps.common_kernel (hw : FullMaps w) (hk : 2 ≤ k) (ht : 0 ≤ t)
    (h : ∀ a, 0 < w a → ∀ i, (a i).ker = K) :
    rankLoss w t = log (Nat.card F) * xorLoss k t := by
  have hc : Component w K := by
    intro a ha
    refine ⟨⊥,fun i => ⟨?_,h a ha i⟩⟩
    rw [← h a ha i]
    exact bot_unique (AddSubgroup.map_le_iff_le_comap.mpr le_rfl)
  obtain ⟨a,ha⟩ := w.positive
  let i : Fin k := ⟨0,by omega⟩
  have he := image_cost ⊤ (a i)
  rw [hw a ha i,hsize_top,h a ha i] at he
  exact le_antisymm (hw.bound hk ht) (by rw [he];exact hc.lower hw hk ht)

end
end ModuleSAT

