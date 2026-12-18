module
public import UE.Slot

@[expose] public section
namespace UE
open Real Finset Fintype
noncomputable section

open Function

variable {A J : Type} [DecidableEq J]

def Complete (P : (J → A) → Prop) :=
  ∀ (j : J) (y : J → A), ∃! a, P (update y j a)

theorem Complete.single {P : (J → A) → Prop} (h : Complete P) : Single P := by
  intro j y z hy hz he
  have hzy : update y j (z j) = z := by
    funext i
    by_cases hi : i = j
    · subst i; simp
    · rw [update_of_ne hi]; exact he i hi
  have h0 : y j = z j :=
    (h j y).unique (by simpa using hy) (by rwa [hzy])
  funext i
  by_cases hi : i = j
  · rwa [hi]
  exact he i hi

def doubled (P : (J → A) → Prop) (x : J → A × A) : Prop :=
  P (fun j => (x j).1) ∧ P (fun j => (x j).2)

theorem Complete.doubled_ok {P : (J → A) → Prop} (h : Complete P) :
    Complete (doubled P) := by
  intro j y
  let u (i : J) := (y i).1
  let v (i : J) := (y i).2
  have he (a : A × A) : doubled P (update y j a) ↔
        P (update u j a.1) ∧ P (update v j a.2) := by
    have e1 : (fun i => (update y j a i).1) = update u j a.1 := by
      funext i; by_cases hi : i = j <;> simp [hi,u]
    have e2 : (fun i => (update y j a i).2) = update v j a.2 := by
      funext i; by_cases hi : i = j <;> simp [hi,v]
    unfold doubled
    rw [e1, e2]
  obtain ⟨a,ha,ua⟩ := h j u
  obtain ⟨b,hb,ub⟩ := h j v
  refine ⟨(a,b), (he _).mpr ⟨ha,hb⟩, ?_⟩
  intro c hc
  exact Prod.ext (ua c.1 ((he c).mp hc).1) (ub c.2 ((he c).mp hc).2)

variable [Fintype A] [Nonempty A]

def delta (P : (J → A) → Prop) [DecidablePred P] (x : J → A) : ℝ :=
  (if P x then (1 : ℝ) else 0) - (Fintype.card A : ℝ)⁻¹

theorem zeroSlot {P : (J → A) → Prop} [DecidablePred P] (h : Complete P)
    (j : J) (x : J → A) : ∑ a, delta P (update x j a) = 0 := by
  obtain ⟨a,ha,hu⟩ := h j x
  have hp : (0:ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  unfold delta
  rw [sum_sub_distrib, Fintype.sum_eq_single a, ite_eq_left ha, sum_const,
      card_univ, nsmul_eq_mul, mul_inv_cancel₀ hp.ne', sub_self]
  exact fun b hb => ite_eq_right fun h' => hb (hu b h')

omit [DecidableEq J] in
theorem deltaBound (P : (J → A) → Prop) [DecidablePred P] (x : J → A) :
    |delta P x| ≤ 1 := by
  have hp : (1:ℝ) ≤ Fintype.card A := by exact_mod_cast (Fintype.card_pos (α := A))
  have hi : (Fintype.card A : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp
  have h0 : (0:ℝ) ≤ (Fintype.card A : ℝ)⁻¹ := by positivity
  unfold delta
  rw [abs_le]
  split <;> constructor <;> linarith

end
end UE

