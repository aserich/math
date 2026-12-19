-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Occupancy

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


namespace Counts

variable {α : Type}

lemma retention_agree (r : ℝ) (xs : List α) (G H : List α → ℝ)
    (h : ∀ ys, ys.Sublist xs → G ys = H ys) :
    retain r xs G = retain r xs H := by
  induction xs generalizing G H with
  | nil => exact h [] (.refl _)
  | cons a xs ih =>
    rw [retain,retain]
    apply ih
    intro ys hs
    rw [h _ (hs.cons_cons a),h _ (hs.cons a)]

lemma retention_length (r : ℝ) (xs : List α) :
    retain r xs (fun ys => (ys.length:ℝ)) = r * xs.length := by
  induction xs with
  | nil => simp [retain]
  | cons a xs ih =>
    rw [retain,List.length_cons,Nat.cast_succ,mul_add,mul_one,← ih]
    conv_rhs => rhs; rw [← retention_const r xs r]
    rw [← retention_add]
    congr 1
    funext ys
    rw [List.length_cons,Nat.cast_succ]; ring

lemma sublist_lips {xs ys : List α} (hs : xs.Sublist ys) {G : List α → ℝ} {B : ℝ}
    (ho : Sym G) (hg : Lips G B) :
    |G ys - G xs| ≤ B * ((ys.length:ℝ) - xs.length) := by
  induction hs generalizing G with
  | slnil => simp
  | @cons us vs a _ ih =>
    rw [List.length_cons,Nat.cast_succ,add_sub_right_comm,mul_add,mul_one,add_comm]
    exact (abs_sub_le _ _ _).trans (add_le_add (hg a vs) (ih ho hg))
  | @cons_cons us vs a _ ih =>
    rw [List.length_cons,List.length_cons,Nat.cast_succ,Nat.cast_succ,add_sub_add_right_eq_sub]
    apply ih (G := fun zs => G (a::zs))
    · exact fun h => ho (h.cons a)
    · intro b zs
      dsimp only
      rw [ho (List.Perm.swap b a zs)]
      exact hg b _

variable [DecidableEq α]

lemma duplicate_lips {G : List α → ℝ} {B : ℝ} (h : Regular G B) (xs : List α) :
    |G xs - G xs.toFinset.toList| ≤ B * ((xs.length:ℝ) - xs.toFinset.card) := by
  have he := sublist_lips (G := G) (B := B) xs.dedup_sublist h.order h.cost
  have hh := List.toFinset_toList (List.nodup_dedup xs)
  rw [List.toFinset_dedup] at hh
  have hc := List.toFinset_card_of_nodup (List.nodup_dedup xs)
  rw [List.toFinset_dedup] at hc
  rw [hc,h.order hh]
  exact he


lemma retained_length (r : ℝ) {xs : List α} (hn : xs.Nodup) :
    retainedSet r xs (fun X => (X.card:ℝ)) = r * xs.length := by
  rw [← retention_length]
  exact retention_agree _ xs _ _ fun _ h => by simp only [List.toFinset_card_of_nodup (h.nodup hn)]

lemma retained_regular (r : ℝ) {xs : List α} (hn : xs.Nodup)
    {G : List α → ℝ} {B : ℝ} (h : Regular G B) :
    retainedSet r xs (fun X => G X.toList) = retain r xs G :=
  retention_agree _ xs _ _ fun _ hs => h.order (List.toFinset_toList (hs.nodup hn))

end Counts

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
