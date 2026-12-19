module
public import ModuleSAT.Increment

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

/-- The limiting log index per variable in the product of target groups. -/
def pressure (w : Marks G F k) (H : AddSubgroup F) (t : ℝ) :=
  t * hsize H + best w t 0 - best (quotientLaw w H) t 0

theorem deficit_mean (w : Marks G F k) (H : AddSubgroup F) (h : Density M t) :
    Tendsto (fun n => (draws w (n+1) (M n)).E (deficit H) / (n+1:ℝ))
      atTop (𝓝 (pressure w H t)) := by
  refine (((h.next.mul_const (hsize H)).add (rank_limit w h)).sub
    (rank_limit (quotientLaw w H) h)).congr (fun n => ?_)
  have he : (draws w (n+1) (M n)).E (fun Z => rawLog (reduced H Z)) =
      rankMean (quotientLaw w H) (n+1) (M n) := by
    rw [← draws_log,← quotient_draws,Dist.image_E]
  change _ = (draws w (n+1) (M n)).E (fun Z =>
    M n * hsize H + rawLog Z - rawLog (reduced H Z)) / _
  rw [Dist.sub,Dist.add,Dist.const,draws_log,he,sub_div,add_div,div_mul_eq_mul_div]

theorem volume_limit (w : Marks G F k) (h : Density M t) (hd : Density D 0) :
    Tendsto (fun n => volume w (n+1) (M n) (D n) / (n+1:ℝ))
      atTop (𝓝 (best w t 0)) := by
  have he : Vanishes (fun n => volume w (n+1) (M n) (D n) / (n+1:ℝ) -
        rankMean w (n+1) (M n) / (n+1:ℝ)) := by
    refine (Vanishes.right hd.next (log (Nat.card G))).bound (Eventually.of_forall fun n => ?_)
    rw [← sub_div,abs_div,abs_of_pos (show (0:ℝ) < n+1 by positivity),div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (volume_cost _ _ _) (by positivity)
  simpa only [sub_add_cancel,zero_add] using
    (show Tendsto _ _ _ from he).add (rank_limit w h)

theorem pressure_limit (w : Marks G F k) (H : AddSubgroup F) (h : Density M t) (hd : Density D 0) :
    Tendsto (fun n => pinnedDeficit w H (n+1) (M n) (D n) / (n+1:ℝ))
      atTop (𝓝 (pressure w H t)) := by
  refine (((h.next.mul_const (hsize H)).add (volume_limit w h hd)).sub
    (volume_limit (quotientLaw w H) h hd)).congr (fun n => ?_)
  rw [pinnedDeficit_eq,sub_div,add_div,div_mul_eq_mul_div]

theorem pressure_nn (w : Marks G F k) (H : AddSubgroup F) (ht : 0 ≤ t) :
    0 ≤ pressure w H t :=
  ge_of_tendsto (deficit_mean w H (count_density ht))
    (Eventually.of_forall fun _ => div_nonneg
      (Dist.nonneg _ fun _ => deficit_nn _ _) (by positivity))

theorem pressure_bound (w : Marks G F k) (H : AddSubgroup F) (ht : 0 ≤ t) :
    t * hsize H - log (Nat.card G) ≤ pressure w H t := by
  have hp : 0 ≤ best w t 0 := by
    apply ge_of_tendsto (rank_limit w (count_density ht))
    exact Eventually.of_forall fun _ => div_nonneg
      (Dist.nonneg _ fun _ => hsize_nonneg _) (by positivity)
  unfold pressure
  linarith [best_le (quotientLaw w H) ht le_rfl]

theorem pressure_mono (w : Marks G F k) (H : AddSubgroup F) (ht : 0 ≤ t) (h : t ≤ s) :
    pressure w H t ≤ pressure w H s := by
  apply le_of_tendsto_of_tendsto (pressure_limit w H (count_density ht) span_thin.sparse)
    (pressure_limit w H (count_density (ht.trans h)) span_thin.sparse)
  exact Eventually.of_forall fun n => div_le_div_of_nonneg_right (pinnedDeficit_mono _ _ _
    (Nat.floor_mono (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n)))) (by positivity)

@[simp] theorem pressure_zero (w : Marks G F k) (H : AddSubgroup F) :
    pressure w H 0 = 0 := by
  simp [pressure,best_init _ (le_refl (0 : Rate G))]

theorem residual_next (w : Marks G F k) (h : Density M t) (hd : Thin D) :
    Vanishes (fun n => view w (n+1) (M n) (D n) (residual w t)) := by
  have hh {X : ℕ → ℕ} {a : ℝ} (hx : Density X a) : Density (fun n => X (n-1)) a := by
    unfold Density
    apply (tendsto_add_atTop_iff_nat 1).1
    simpa only [Nat.add_sub_cancel,Nat.cast_succ] using hx.next
  have hu : Thin (fun n => D (n-1)) := by
    refine ⟨hh hd.sparse,?_⟩
    apply (tendsto_add_atTop_iff_nat 1).1
    simpa using hd.grows
  simpa only [Vanishes,Nat.add_sub_cancel] using (tendsto_add_atTop_iff_nat 1).2
    (show Tendsto _ _ _ from residual_limit w (hh h) hu)

end
end ModuleSAT

