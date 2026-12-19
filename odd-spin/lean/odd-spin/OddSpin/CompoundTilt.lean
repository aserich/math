module
public import OddSpin.InteractionLog
public import OddSpin.Bound

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Composition of two exponential changes of density -/
variable {X Y Z U V : Type} {m : ℝ}

lemma iter_norm (P : Law X) (Q : Law Y) (a : X → U) (c : X → Y → Z)
    (g : X → ℝ) (b : Z → ℝ) (e : U → Y → ℝ)
    (he : ∀ x y, b (c x y) = g x + e (a x) y) (m : ℝ) :
    norm (P.bind₂ Q c) m b = norm P m g *
      norm (((weighted P m g).map a).raw Q e) m id := by
  unfold norm
  rw [Law.raw_avg,Law.map_avg,weighted_eq,Law.bind₂_avg]
  dsimp only [id]
  erw [mul_div_cancel₀ _ (norm_pos P m g).ne']
  simp only [he,mul_add,Real.exp_add,Law.scale]

lemma iter_free (P : Law X) (Q : Law Y) (a : X → U) (c : X → Y → Z)
    (g : X → ℝ) (b : Z → ℝ) (e : U → Y → ℝ)
    (he : ∀ x y, b (c x y) = g x + e (a x) y) (m : ℝ) :
    free (P.bind₂ Q c) m b = free P m g +
      free (((weighted P m g).map a).raw Q Prod.mk) m (fun z => e z.1 z.2) := by
  by_cases hm : m=0
  · simp [free,hm,Law.raw_avg,weighted_eq,norm,he,Law.add]
  simp only [free,ite_eq_right hm]
  have hz : norm (((weighted P m g).map a).raw Q e) m id =
      norm (((weighted P m g).map a).raw Q Prod.mk) m (fun z => e z.1 z.2) := by
    simp only [norm,Law.raw_avg]; rfl
  rw [iter_norm P Q a c g b e he, hz, Real.log_mul (norm_pos ..).ne' (norm_pos ..).ne',add_div]

lemma iter_weight (P : Law X) (Q : Law Y) (a : X → U) (c : X → Y → Z)
    (g : X → ℝ) (b : Z → ℝ) (e : U → Y → ℝ)
    (he : ∀ x y, b (c x y) = g x + e (a x) y) (m : ℝ)
    (r : Z → ℝ) (w : U → Y → ℝ) (hw : ∀ x y, r (c x y) = w (a x) y) :
    (weighted (P.bind₂ Q c) m b).avg r =
      (weighted (((weighted P m g).map a).raw Q Prod.mk) m (fun z => e z.1 z.2)).avg
        (fun z => w z.1 z.2) := by
  have hz : norm (((weighted P m g).map a).raw Q e) m id =
      norm (((weighted P m g).map a).raw Q Prod.mk) m (fun z => e z.1 z.2) := by
    simp only [norm,Law.raw_avg]; rfl
  rw [weighted_eq,weighted_eq,iter_norm P Q a c g b e he,hz,
    Law.raw_avg, Law.map_avg,weighted_eq, Law.bind₂_avg]
  simp only [he,hw,mul_add,Real.exp_add,mul_assoc,Law.scale]
  ring


end
end OddSpin.Layer
