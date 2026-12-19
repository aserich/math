module

public import Capacity.Projection
public import Capacity.Affinity

/-! A site can contain many dependent bit marginals. Its input is a
finite vector. Every incoming observation reads just one coordinate. -/

@[expose] public section
namespace Capacity
open Finset
noncomputable section

/-- Summing one-socket comparisons over a finite set. -/
theorem patching {I E : Type*} [Fintype I] [Preorder E]
    (F : (I → E) → ℝ) (x y : I → E) (h : x ≤ y) (D : I → ℝ)
    (step : ∀ i u v, u ≤ y → v ≤ y → u i = x i → v i = y i →
      (∀ j, j ≠ i → u j = v j) → D i ≤ F v - F u) :
    ∑ i,D i ≤ F y - F x := by
  classical
  let c (s : Finset I) (i : I) := if i ∈ s then y i else x i
  have hc (s : Finset I) : c s ≤ y := by
    intro i
    unfold c
    split <;> [apply le_rfl; exact h i]
  have hs (s : Finset I) : ∑ i ∈ s,D i ≤ F (c s) - F x := by
    induction s using Finset.induction_on with
    | empty => simp [c]
    | @insert a s ha ih =>
      rw [sum_insert ha]
      have h' := step a _ _ (hc s) (hc (insert a s))
        (by simp [c,ha]) (by simp [c]) (fun j hj ↦ by simp [c,hj])
      linarith
  simpa only [c,mem_univ,ite_true] using hs univ

namespace Ch

variable {A I : Type} [Fintype I] [DecidableEq I]

def input (s : I → A → B₂) (x : I → BC) (i : I) := pull (s i) (x i)
def held (L : Ch A) (s : I → A → B₂) (x : I → BC) := L.pair (all (input s x))
def rest (L : Ch A) (s : I → A → B₂) (x : I → BC) (i : I) :=
  L.pair (all fun j : {j // j ≠ i} ↦ input s x j)

variable (L : Ch A) (s : I → A → B₂) (x : I → BC)
abbrev splitObs (i : I) := (rest L s x i).pair (pull (s i) (x i))
abbrev takeOne (i : I) :=
  Equiv.piSplitAt i (fun j ↦ (x j).Y)

theorem split_forward (i : I) :
    splitObs L s x i ≤ held L s x := by
  apply proj (x:=splitObs L s x i) (y:=held L s x)
    (fun z ↦ ((z.1,fun j ↦ z.2 j.1), z.2 i))
  intro a f
  change ((L.Y × ((j : {j // j ≠ i}) → (x j).Y)) × (x i).Y) → ℝ at f
  change (((L.law a).tensor (FD.pi fun j : {j // j ≠ i} ↦ (x j).law (s j a))).tensor
    ((x i).law (s i a))).E f = _
  rw [FD.tensor_E,FD.tensor_E]
  change _ = ((L.law a).tensor (FD.pi fun j ↦ (x j).law (s j a))).E (fun b ↦ f ((b.1,fun j ↦ b.2 j.1),b.2 i))
  rw [FD.tensor_E]
  apply FD.agree
  intro l
  let p := fun j ↦ (x j).law (s j a)
  have he := FD.pi_split p i
  have hx := congrArg (fun r ↦ r.E (fun z ↦ f ((l,z.2),z.1))) he
  rw [FD.map_E, FD.tensor_E] at hx
  exact (FD.swap _ _ fun b c ↦ f ((l,b),c)).trans hx.symm

theorem split_backward (i : I) : held L s x ≤ splitObs L s x i := by
  apply proj (x:=held L s x) (y:=splitObs L s x i)
    (fun z ↦ (z.1.1,(takeOne x i).symm (z.2,z.1.2)))
  intro a f
  change (L.Y × ((j : I) → (x j).Y)) → ℝ at f
  let p := fun j ↦ (x j).law (s j a)
  change ((L.law a).tensor (FD.pi p)).E _ =
    (((L.law a).tensor (FD.pi fun j : {j // j ≠ i} ↦ p j)).tensor (p i)).E (fun b ↦ f (b.1.1,(takeOne x i).symm (b.2,b.1.2)))
  rw [FD.tensor_E,FD.tensor_E,FD.tensor_E]
  apply FD.agree
  intro l
  rw [FD.pi_split_E p i]
  exact FD.swap _ _ (fun b c ↦ f (l,(takeOne x i).symm (b,c)))

theorem rest_mono {x x' : I → BC} (h : x ≤ x') (i : I) :
    rest L s x i ≤ rest L s x' i :=
  pair_mono le_rfl (all_mono (fun j ↦ pull_mono (s j) (h j)))

theorem rest_eq {x x' : I → BC} {i : I} (h : ∀ j, j ≠ i → x j = x' j) :
    rest L s x i = rest L s x' i := by
  have he : (fun j : {j // j ≠ i} ↦ input s x j) =
      fun j : {j // j ≠ i} ↦ input s x' j := funext fun j ↦ by rw [input,input,h _ j.property]
  exact congrArg (fun u ↦ L.pair (all u)) he

theorem held_mono {x x' : I → BC} (h : x ≤ x') :
    held L s x ≤ held L s x' := pair_mono le_rfl
      (all_mono (fun i ↦ pull_mono (s i) (h i)))

variable [Fintype A] (p : FD A)

def cavity (i : I) := focus p (s i) (rest L s x i)
def value := (held L s x).info p

theorem cavity_mono {x x' : I → BC} (h : x ≤ x') (i : I) :
    cavity L s x p i ≤ cavity L s x' p i :=
  focus_mono p (s i) (rest_mono _ _ h i)

theorem value_slot (hs : ∀ i, p.map (s i) = fair) (i : I) :
    value L s x p = (rest L s x i).info p + (x i).gain fair (cavity L s x p i) := by
  have he := gain_focus p (s i) (rest L s x i) (x i)
  rw [hs] at he
  rw [value, le_antisymm (info_mono p (split_backward L s x i))
    (info_mono p (split_forward L s x i)), cavity,← he, gain, add_sub_cancel]

theorem whole_slot (hs : ∀ i,p.map (s i) = fair) (i : I) :
    (focus p (s i) (held L s x)).residual fair =
      ((cavity L s x p i).pair (x i)).residual fair := by
  have h : ∀ b, 0 < (p.map (s i)) b := by rw [hs]; exact FD.unif_pos
  rw [cavity,← focus_pair p (s i) (rest L s x i) (x i) h]
  exact le_antisymm (residual_anti _ (focus_mono p _ (split_forward L s x i)))
    (residual_anti _ (focus_mono p _ (split_backward L s x i)))

theorem site_step {x y : I → BC} (hs : ∀ i,p.map (s i) = fair) (h : x ≤ y) :
    (∑ i, ((y i).gain fair (cavity L s y p i) - (x i).gain fair (cavity L s y p i))) ≤
      value L s y p - value L s x p := by
  apply patching (fun u ↦ value L s u p) x y h
  intro i u v hu _ hx hy he
  have hc : cavity L s u p i = cavity L s v p i :=
    congrArg (focus p (s i)) (rest_eq L s he)
  rw [value_slot L s v p hs i,value_slot L s u p hs i,← hc,← rest_eq L s he,hx,hy,
      add_sub_add_left_eq_sub]
  exact mixed _ (h i) (cavity_mono L s p hu i)

end Ch
end
end Capacity

