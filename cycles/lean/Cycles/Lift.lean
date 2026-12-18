module
public import Cycles.Policy

@[expose] public section
namespace Cycles
noncomputable section
open MeasureTheory Filter Finset Labels Cycles.Frame
open scoped Classical

namespace ScanLaw

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [LinearOrder X] [OrderBot X]

def Clear (B : Finset I) (t : I → ℝ) := ∀ i ∈ B, ∀ j ∈ B, t i = t j → i = j

omit [DecidableEq I] in
theorem ms_clear (B : Finset I) :
    MeasurableSet {w : Sample I | Clear B w.1} := by
  unfold Clear
  exact ms_all fun i => (ms_const _).imp <| ms_all fun j => (ms_const _).imp <|
    (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst)
      ((measurable_pi_apply j).comp measurable_fst)).imp (ms_const _)

omit [DecidableEq I] in
theorem clear_lt {B : Finset I} {t : I → ℝ} (hc : Clear B t)
    {i j : I} (hi : i ∈ B) (hj : j ∈ B) :
    Labels.rank t i < Labels.rank t j ↔ t i < t j := by
  rw [rank_key]
  exact or_iff_left (fun h => h.2.ne (congrArg _ (hc i hi j hj h.1)))

variable (L : ScanLaw I X) (F : Frame I) (s : ℕ)

def lift (hL : F.Causal s L.θ) : Policy I X where
  p w i := if Clear (F.B s i) w.1 then
    L.θ (Labels.rank w.1,i) (L.g.tag ∘ w.2) else L.g.law.image (fun _ => ⊥)
  meas i x := by
    have hh : Code (fun w : Sample I => (Labels.rank w.1,L.g.tag ∘ w.2)) :=
      (rank_code.comp measurable_fst).pair
        (Code.pi (fun j => L.g.tag_code.comp ((measurable_pi_apply j).comp measurable_snd)))
    have he (w : Sample I) : (if Clear (F.B s i) w.1 then
        L.θ (Labels.rank w.1,i) (L.g.tag ∘ w.2) else L.g.law.image (fun _ => ⊥)) x =
        if Clear (F.B s i) w.1 then L.θ (Labels.rank w.1,i) (L.g.tag ∘ w.2) x
        else (L.g.law.image (fun _ => (⊥ : X))) x := by split <;> rfl
    simp_rw [he]
    exact Measurable.ite (ms_clear _) (hh.meas (fun z => L.θ (z.1,i) z.2 x)) measurable_const
  earlier i t u v h := by
    dsimp only
    split
    next hc =>
      apply hL (F.link_id s (Labels.rank t,i))
      intro j hj he
      exact congrArg L.g.tag (h j ((clear_lt hc hj (F.center s i)).mp he)).symm
    next => rfl
omit [Fintype I] [DecidableEq I] in
theorem clear_of {i j : I} {e : Equiv.Perm I} (he : F.Iso s i j e)
    {t v : I → ℝ} (ht : ∀ a ∈ F.B s i, v (e a) = t a)
    (hv : Clear (F.B s j) v) : Clear (F.B s i) t := by
  intro a ha b hb h
  exact e.injective (hv _ ((F.ball he _).mpr ha) _ ((F.ball he _).mpr hb)
    (by rw [ht a ha,ht b hb,h]))

theorem lift_local (hL : F.Causal s L.θ) : (L.lift F s hL).Local F s := by
  intro i j e he w z ht hu
  have ht' (b : I) (hb : b ∈ F.B s j) : w.1 (e.symm b) = z.1 b := by
    have h := ht _ ((F.ball (F.inv he) b).mpr hb)
    simpa using h.symm
  have hiff : Clear (F.B s i) w.1 ↔ Clear (F.B s j) z.1 :=
    ⟨clear_of F s (F.inv he) ht',clear_of F s he ht⟩
  by_cases hc : Clear (F.B s i) w.1
  · simp only [lift,hc,hiff.mp hc,ite_true]
    have lk : F.Link s (Labels.rank w.1,i) (Labels.rank z.1,j) e := by
      refine ⟨he,?_⟩
      intro a ha b hb
      rw [clear_lt (hiff.mp hc) ((F.ball he _).mpr ha) ((F.ball he _).mpr hb),
        clear_lt hc ha hb,ht a ha,ht b hb]
    apply hL lk
    intro a ha h
    exact congrArg L.g.tag (hu a ha ((clear_lt hc ha (F.center s _)).mp h))
  · simp only [lift,hc,mt hiff.mpr hc,ite_false]

theorem lift_ae (hL : F.Causal s L.θ) (H : (I → X) → ℝ) (t : I → ℝ)
    (ht : Function.Injective t) :
    ∀ᵐ u ∂cube I, (L.lift F s hL).payoff H (t,u) =
      (∑ i, (L.θ (Labels.rank t,i) (L.g.tag ∘ u)).H) +
        H (L.Y (Labels.rank t) (L.g.tag ∘ u)) := by
  filter_upwards [all_in] with u hu
  have hp (i : I) : (L.lift F s hL).p (t,u) i = L.θ (Labels.rank t,i) (L.g.tag ∘ u) :=
    ite_eq_left (show Clear (F.B s i) t from fun _ _ _ _ he => ht he)
  have he : (L.lift F s hL).output (t,u) = L.Y (Labels.rank t) (L.g.tag ∘ u) := by
    funext i
    rw [Policy.output,hp]
    exact (L.g.tag_draw (hu i).2 (L.mem _ _)).symm
  simp only [Policy.payoff,hp,he]

theorem lift_value (hL : F.Causal s L.θ) (H : (I → X) → ℝ) :
    (L.lift F s hL).value H = L.value H := by
  rw [Policy.value,labels,integral_prod _ ((L.lift F s hL).payoff_int _),
    value,energy,total,← Dist.add]
  rw [← integrate_rank (I := I)]
  apply integral_congr_ae
  filter_upwards [distinct] with t ht
  rw [← Dist.add]
  exact (integral_congr_ae (L.lift_ae F s hL H t ht)).trans
    (L.g.tag_iid (fun u => (∑ i, (L.θ (Labels.rank t,i) u).H) + H (L.Y (Labels.rank t) u)))

end ScanLaw
end
end Cycles
