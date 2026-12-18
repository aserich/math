module
public import Profiles.Blend

@[expose] public section
namespace Profiles
open Real Finset Filter Topology
noncomputable section
open Sockets Selection
variable {X Y I J A B T U S Q : Type} {a b c d : ℝ} {k m n : ℕ}
variable [Fintype Q]

namespace Code

def scale (Q : Type) [Fintype Q] (b : ℝ) := Fintype.card Q * max b 0 + 1
theorem pos (Q : Type) [Fintype Q] (b : ℝ) : 0 < scale Q b := by unfold scale;positivity

def piece (b : ℝ) (u : Q → ℝ) (i : Q) := min (max b 0) (max 0 (u i)) / scale Q b

def card (b : ℝ) (u : Q → ℝ) : Selection.Dist (Option Q) := by
  let p := piece b u
  let v : Option Q → ℝ := fun x => x.elim (1-∑ i, p i) p
  refine ⟨v,?_,?_⟩
  · intro j
    cases j with
    | none =>
      change 0 ≤ 1 - ∑ i, piece b u i
      rw [sub_nonneg]
      simp only [piece,← sum_div]
      rw [div_le_iff₀ (pos _ _),one_mul]
      exact (sum_le_sum (fun i (_ : i ∈ (univ : Finset Q)) =>
        min_le_left (max b 0) (max 0 (u i)))).trans (by simp [scale])
    | some j =>
      exact div_nonneg (le_min (le_max_right _ _) (le_max_left _ _)) (pos _ _).le
  · simp [v,Fintype.sum_option]

def read (b : ℝ) (p : Selection.Dist (Option Q)) (i : Q) := scale Q b * p (some i)

theorem read_card (u : Q → ℝ) (hu : u ∈ box Q 0 b) : read b (card b u) = u := by
  funext i
  change scale Q b * piece b u i = u i
  rw [piece,mul_div_cancel₀ _ (pos Q b).ne',max_eq_right (hu i).1,
    min_eq_right ((hu i).2.trans (le_max_left _ _))]

theorem card_ct : Continuous (card (Q := Q) b) := by
  have hp (i : Q) : Continuous fun u : Q → ℝ => piece b u i :=
    (continuous_const.min (continuous_const.max (continuous_apply i))).div_const _
  apply Continuous.subtype_mk
  apply continuous_pi
  rintro (_|i)
  · exact continuous_const.sub (continuous_finsetSum _ fun i _ => hp i)
  · exact hp i

theorem read_ct : Continuous (read (Q := Q) b) :=
  continuous_pi fun i => continuous_const.mul (Selection.Dist.continuous_apply (some i))

def law (b : ℝ) (L : Rate Q) : Trial (Option Q) := lawOf (atom none) (push L (card b))

theorem law_eq {L : Rate Q} (h : Chan L b) {F : Selection.Dist (Option Q) → ℝ}
    (hF : Continuous F) :
    av (law b L) F = L (F ∘ card b) :=
  av_lawOf _ (UnitEval.of_rules (h.toMean.map card_ct).toRules
    (h.toMean.map card_ct).pos (h.toMean.map card_ct).unit) hF

theorem reconstruct {L : Rate Q} (h : Chan L b) {F : (Q → ℝ) → ℝ}
    (hF : Continuous F) :
    av (law b L) (F ∘ read b) = L F := by
  rw [law_eq h (hF.comp read_ct)]
  exact Supports.eq h.supp h.toRules ((hF.comp read_ct).comp card_ct) hF
    fun u hu => congrArg F (read_card _ hu)

theorem varies {Z : Type} [TopologicalSpace Z] {G : Z → Rate Q}
    (h : ∀ z, Chan (G z) b) (g : Varies G) : Continuous fun z => law b (G z) := by
  apply law_ct
  intro F hF
  simp_rw [fun z => law_eq (h z) hF]
  exact g.ct (hF.comp card_ct)

end Code

end
end Profiles

