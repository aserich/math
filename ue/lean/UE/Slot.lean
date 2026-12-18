module
public import UE.Code

@[expose] public section
namespace UE
open Real Finset Fintype
noncomputable section

variable {A J : Type}

/-- At most one completion for every deleted slot. -/
def Single (P : (J → A) → Prop) : Prop :=
  ∀ (j : J) (y z : J → A), P y → P z → (∀ i, i ≠ j → y i = z i) → y = z

/-- The condition used by the two-solution calculation. -/
theorem singlePair (P : (J → A) → Prop) (h : Single P) :
    Single (fun y : J → A × A => P (fun j => (y j).1) ∧ P (fun j => (y j).2)) := by
  intro j y z hy hz he
  have h1 := h j _ _ hy.1 hz.1 (fun i hi => congrArg Prod.fst (he i hi))
  have h2 := h j _ _ hy.2 hz.2 (fun i hi => congrArg Prod.snd (he i hi))
  exact funext fun i => Prod.ext (congrFun h1 i) (congrFun h2 i)

variable [Fintype A] [Fintype J] [DecidableEq J]

def puncture (c : J → A → ℝ) (j : J) (y : J → A) : ℝ :=
  ∑ i ∈ univ.erase j, c i (y i)

theorem punctureCode (P : (J → A) → Prop) [DecidablePred P] (h : Single P)
    (c : J → A → ℝ) (hc : ∀ i, Code (c i)) (j : J) :
    Code (fun y : Subtype P => puncture c j y.val) := by
  let r : Subtype P → {i : J // i ≠ j} → A := fun y i => y.val i
  have hr : Function.Injective r := by
    intro y z e
    apply Subtype.ext
    exact h j y.val z.val y.property z.property (fun i hi => congrFun e ⟨i,hi⟩)
  have hq := (productCode (D := fun _ : {i : J // i ≠ j} => A)
    (fun i => c i.val) (fun i => hc i.val)).restrict r hr
  refine hq.mono (fun y => ?_)
  unfold puncture
  rw [sum_subtype (univ.erase j) (p := fun i => i ≠ j) (by simp)]
 
omit [Fintype A] in
theorem punctureMix (c : J → A → ℝ) (w : J → ℝ) (hs : ∑ i, w i = 1)
    (y : J → A) :
    (∑ i, w i * puncture c i y) = ∑ i, (1 - w i) * c i (y i) := by
  have h : ∀ i, puncture c i y = ∑ j, c j (y j) - c i (y i) := by
    intro i
    exact eq_sub_of_add_eq (sum_erase_add _ (fun j => c j (y j)) (mem_univ i))
  simp_rw [h, mul_sub, sub_mul, one_mul]
  rw [sum_sub_distrib, ← Finset.sum_mul, hs, one_mul, sum_sub_distrib]

theorem slotCode (P : (J → A) → Prop) [DecidablePred P] (h : Single P)
    (c : J → A → ℝ) (hc : ∀ i, Code (c i))
    (w : J → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    Code (fun y : Subtype P => ∑ j, (1-w j) * c j (y.val j)) := by
  exact (mix (fun j (y : Subtype P) => puncture c j y.val) w hw hs
    (punctureCode P h c hc)).mono fun y => (punctureMix c w hs y.val).le

end
end UE

