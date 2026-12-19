module
public import ModuleSAT.Inside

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

def insideLaw (w : Marks G F k) (K : AddSubgroup G) (J : AddSubgroup F) : Marks K J k :=
  w.image (fun a => inside K J ∘ a)

theorem Shared.full (hw : Shared w K J) : FullMaps (insideLaw w K J) := by
  intro a ha i
  obtain ⟨b,hb,rfl⟩ := image_pos.mp ha
  exact AddSubgroup.map_top_of_surjective _ (inside_onto (hw b hb i))

theorem inside_sample (w : Marks G F k) (K : AddSubgroup G) (J : AddSubgroup F)
    (n : ℕ) [NeZero n] : (rowLaw w n).image (insideRow K J) = rowLaw (insideLaw w K J) n := by
  apply Dist.ext_E
  intro f
  simp only [rowLaw,insideLaw,Dist.image_E,Dist.prod_E];rfl

theorem Shared.onto (hw : Shared w K J) [NeZero n] {Z : Batch G F k n m}
    (h : 0 < draws w n m Z) : Onto (fun e => (Z e).1) K J := by
  intro e i
  have he : 0 < rowLaw w n (Z e) := iid_positive.mp h e
  rw [rowLaw,Dist.prod_apply] at he
  exact hw _ (pos_of_mul_pos_left he (Dist.nn _ _)) i

theorem Shared.finite (hw : Shared w K J) (hh : H ≤ J) (n : ℕ) [NeZero n] (m : ℕ) :
    (draws w n m).E (deficit H) ≤ (draws (insideLaw w K J) n m).E (deficit ⊤) := by
  rw [draws,draws,← inside_sample,← iid_map]
  exact on_pos _ fun _ h => inside_deficit (hw.onto h) hh

theorem Shared.bound (hw : Shared w K J) (hk : 2 ≤ k) (ht : 0 ≤ t) (hh : H ≤ J) :
    pressure w H t ≤ hsize J * xorLoss k t := by
  refine le_trans ?_ (hw.full.bound hk ht)
  rw [← pressure_top _ ht]
  apply le_of_tendsto_of_tendsto (deficit_mean _ _ (count_density ht))
    (deficit_mean _ _ (count_density ht))
  exact Eventually.of_forall fun _ =>
    div_le_div_of_nonneg_right (hw.finite hh _ _) (by positivity)

theorem Shared.zero (hw : Shared w K J) (hk : 2 ≤ k) (ht : 0 ≤ t) (hh : H ≤ J)
    (hx : xorLoss k t = 0) : pressure w H t = 0 :=
  le_antisymm ((hw.bound hk ht hh).trans_eq (by rw [hx,mul_zero])) (pressure_nn _ _ ht)

theorem Shared.cover [NeZero n] {Z : Batch G F k n m} (hw : Shared w K J)
    (h : 0 < draws w n m Z) (hs : sparseGraph δ Z) (he : ¬ ManyMiss J δ Z) :
    box (Fin m) J ≤ (mat Z).range := by
  have hc : Covers (mat Z).range J :=
    release_pins (fun e => (Z e).2) _ (hw.onto h) hs le_rfl (Nat.lt_ceil.mpr (lt_of_not_ge he))
  exact fun y hy => hc y (mem_box.mp hy)


/-- Correlated slots. For a common image J there is no need to identify the
    limiting pinned law. Only the single test for J is required. -/
theorem Shared.raw (hw : Shared w K J) (hk : 3 ≤ k) (h : Density M t)
    (hs : t < s) (hz : pressure w J s = 0) :
    Vanishes (fun n => chance (draws w (n+1) (M n)) (lacking J)) := by
  let b := stopRadius k (t+1)
  have he := flat_test w J h span_thin.sparse hs hz
  simp_rw [← paired_view] at he
  have hh (δ : ℝ) (hd : 0 < δ) :
      Vanishes (fun n => chance (paired w (n+1) (M n) (spanAt n))
        (fun z => δ < predicted w J z)) :=
    test_zero he hd (fun _ _ => miss_nn _ _ _) (fun _ _ _ hl => hl.le)
  have hu := ((deletion_tail w J h span_thin (radius_pos hk (t+1))).add
      (negligible_zero hh)).add (negligible_zero (fun _ _ => stop_limit w hk h (lt_add_one t)))
  apply hu.vanish (fun _ => chance_nn _ _)
  intro δ _
  refine Eventually.of_forall fun n => ?_
  rw [← paired_prob _ (spanAt n) (lacking J),← paired_prob _ (spanAt n)]
  refine le_trans ?_ (add_le_add (chance_pair _ _ _) le_rfl)
  refine le_trans (chance_delta _ ?_) (chance_pair _ _ _)
  intro z hz' hbad
  rw [paired,Dist.prod_apply] at hz'
  have hz₁ := pos_of_mul_pos_left hz' (Dist.nn _ _)
  by_cases hg : sparseGraph b z.1
  · left
    rcases le_or_gt (predicted w J z) δ with hm|hm
    · exact .inl ⟨hm,Classical.byContradiction fun hn => hbad (hw.cover hz₁ hg hn)⟩
    exact .inr hm
  exact .inr hg

theorem Shared.release (hw : Shared w K J) (hk : 3 ≤ k) (h : Density M t)
    (hs : t < s) (hz : pressure w J s = 0) :
    Vanishes (fun n => chance (experiment w (n+1) (M n)) (lacking J)) :=
  gate_zero _ h (φ := fun _ Z => mask (lacking J Z)) (fun _ _ => mask_nn _)
    (hw.raw hk h hs hz)

end
end ModuleSAT

