module
public import Bethe.Witness
public import Mathlib.Data.Fintype.Powerset

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I]

def active (y : I → Bool) : Finset I := univ.filter (fun i => y i = true)

omit [DecidableEq I] in
@[simp] theorem mem_active {y : I → Bool} {i : I} : i ∈ active y ↔ y i = true := by simp [active]

def activeEquiv (I : Type) [Fintype I] [DecidableEq I] : (I → Bool) ≃ Finset I where
  toFun := active
  invFun s i := decide (i ∈ s)
  left_inv y := by ext i; simp
  right_inv s := by ext i; simp

theorem active_add {y z : I → Bool} {i : I}
    (h : SiteStep i y z) (hz : z i = true) : active z = insert i (active y) := by
  ext j
  by_cases e : j = i
  · simp [e,hz]
  · simp [h _ e,e]

omit [DecidableEq I] [Fintype I] in
theorem SiteStep.unchanged {X : Type} {y z : I → X} {i : I} (h : SiteStep i y z) (he : y i = z i) :
    y = z := funext fun j => (eq_or_ne j i).elim (fun e => e.symm ▸ he) (fun e => (h j e).symm)

omit [DecidableEq I] [Fintype I] in
theorem SiteStep.symm {X : Type} {y z : I → X} {i : I} (h : SiteStep i y z) : SiteStep i z y :=
  fun j he => (h j he).symm

theorem boolean_super (f : Finset I → ℝ)
    (h : ∀ {s t : Finset I}, s ⊆ t → ∀ i ∉ t, f (insert i s) - f s ≤ f (insert i t) - f t)
    (s t : Finset I) : f s + f t ≤ f (s ∪ t) + f (s ∩ t) := by
  have aux (r : Finset I) (ht : ∀ i ∈ r, i ∉ t) :
      f (r ∪ (s ∩ t)) + f t ≤ f (r ∪ t) + f (s ∩ t) := by
    induction r using Finset.induction_on with
    | empty => simp [add_comm]
    | @insert i r hi ih =>
      have hn : i ∉ r ∪ t := by simp [hi,ht i (mem_insert_self ..)]
      have hs : r ∪ (s ∩ t) ⊆ r ∪ t :=
        union_subset_union (Subset.refl _) inter_subset_right
      have hh := h hs i hn
      rw [insert_union,insert_union]
      linarith only [hh,ih fun j hj => ht j (mem_insert_of_mem hj)]
  have ha := aux (s \ t) (fun _ hi => (mem_sdiff.mp hi).2)
  have e : (s \ t) ∪ (s ∩ t) = s := by ext; simp
  have e' : (s \ t) ∪ t = s ∪ t := by ext; simp
  rwa [e,e'] at ha

theorem active_super (f : Finset I → ℝ)
    (h : ∀ {s t : Finset I}, s ⊆ t → ∀ i ∉ t, f (insert i s) - f s ≤ f (insert i t) - f t) :
    Attractive (f ∘ active) := by
  intro y z
  have hu : active (y ⊔ z) = active y ∪ active z := by
    ext i; cases hy : y i <;> cases hz : z i <;> simp [hy,hz]
  have hi : active (y ⊓ z) = active y ∩ active z := by
    ext i; cases hy : y i <;> cases hz : z i <;> simp [hy,hz]
  simp only [Function.comp_apply,hu,hi]
  exact boolean_super _ h _ _

theorem binary_local (F : Frame I) (f : Finset I → ℝ) (k : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (hd : ∀ A i, i ∉ A → |f (insert i A) - f A| ≤ D)
    (hp : ∀ {i j e}, F.Iso k i j e → ∀ A B, i ∉ A → j ∉ B →
      (∀ a ∈ F.B k i, a ∈ A ↔ e a ∈ B) → f (insert i A) - f A = f (insert j B) - f B) :
    LocalCost F (f ∘ active) k D := by
  constructor
  · intro i y z h
    simp only [Function.comp_apply]
    rcases eq_or_ne (y i) (z i) with he|he
    · rw [h.unchanged he,sub_self,abs_zero]; exact hD
    cases hy : y i <;> cases hz : z i <;> simp only [hy,hz,ne_eq,not_true_eq_false] at he
    · rw [active_add h hz]
      exact hd _ _ (by simp [hy])
    · rw [abs_sub_comm,active_add h.symm hy]
      exact hd _ _ (by simp [hz])
  · intro i j e h y z y' z' hy hz ha hb
    have hm : y' j = y i := by simpa [F.root h] using ha i (F.center k i)
    have hn : z' j = z i := by simpa [F.root h] using hb i (F.center k i)
    simp only [Function.comp_apply]
    rcases eq_or_ne (y i) (z i) with he|he
    · rw [hy.unchanged he,hz.unchanged (hm.trans (he.trans hn.symm)),sub_self,sub_self]
    cases hu : y i <;> cases hv : z i <;> simp only [hu,hv,ne_eq,not_true_eq_false] at he
    · rw [active_add hy hv,active_add hz (hn.trans hv)]
      exact hp h _ _ (by simp [hu]) (by simp [hm,hu]) (fun a ha' => by simp [ha a ha'])
    · rw [← neg_sub (f (active y)),← neg_sub (f (active y')),active_add hy.symm hu,
        active_add hz.symm (hm.trans hu)]
      exact congrArg Neg.neg (hp h _ _ (by simp [hv]) (by simp [hn,hv])
        (fun a ha' => by simp [hb a ha']))

end
end Bethe
