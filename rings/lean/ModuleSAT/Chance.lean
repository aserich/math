module
public import ModuleSAT.IID

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section
variable {X Y A : Type} [Fintype X] [Fintype Y] [Fintype A]
  {P : ModuleSAT.Dist X} {Q : ModuleSAT.Dist Y} {f g : X → ℝ}
  {F G : X → Prop} {a b c t p s ε δ : ℝ} {k n m l j : ℕ}

open scoped Classical

def mask (H : Prop) : ℝ := if H then 1 else 0
theorem keep {H : Prop} (h : H) : mask H = 1 := ite_eq_left h
theorem drop {H : Prop} (h : ¬ H) : mask H = 0 := ite_eq_right h
theorem mask_def (H : Prop) [Decidable H] : mask H = if H then 1 else 0 := by
  by_cases hh : H <;> simp [mask,hh]
theorem mask_nn (H : Prop) : 0 ≤ mask H := by unfold mask; split <;> norm_num
theorem mask_le (H : Prop) : mask H ≤ 1 := by unfold mask; split <;> norm_num
theorem mask_mono {H K : Prop} (h : H → K) : mask H ≤ mask K := by
  by_cases hh : H
  · rw [keep hh,keep (h hh)]
  rw [drop hh]
  exact mask_nn _

theorem mask_not (H : Prop) : mask (¬H) = 1 - mask H := by by_cases h : H <;> simp [mask,h]
theorem mask_and (H K : Prop) : mask (H ∧ K) = mask H * mask K := by
  by_cases h : H <;> simp [mask,h]
theorem mask_all (u : X → Prop) : mask (∀ x, u x) = ∏ x, mask (u x) := by
  simp only [mask,Fintype.prod_boole]
  split <;> simp_all

def chance (P : ModuleSAT.Dist X) (F : X → Prop) := P.E fun x => mask (F x)

theorem chance_nn (P : ModuleSAT.Dist X) (F : X → Prop) : 0 ≤ chance P F :=
  P.nonneg fun _ => mask_nn _

theorem chance_le (P : ModuleSAT.Dist X) (F : X → Prop) : chance P F ≤ 1 :=
  (P.mono fun _ => mask_le _).trans_eq (P.const 1)

theorem chance_mono (P : ModuleSAT.Dist X) (h : ∀ x, F x → G x) :
    chance P F ≤ chance P G := P.mono fun x => mask_mono (h x)

theorem chance_not (P : ModuleSAT.Dist X) (F : X → Prop) :
    chance P (fun x => ¬F x) = 1 - chance P F := by
  simp only [chance,mask_not,P.sub,P.const]

theorem chance_pair (P : ModuleSAT.Dist X) (F G : X → Prop) :
    chance P (fun x => F x ∨ G x) ≤ chance P F + chance P G := by
  rw [chance,chance,chance,← P.add]
  apply P.mono
  intro x
  by_cases h : F x
  · rw [keep (Or.inl h : F x ∨ G x),keep h]
    exact le_add_of_nonneg_right (mask_nn _)
  simp [h,mask]

theorem on_pos (P : ModuleSAT.Dist X) (h : ∀ x, 0 < P x → f x ≤ g x) :
    P.E f ≤ P.E g := by
  apply sum_le_sum
  intro x _
  rcases (P.nn x).eq_or_lt with he|he
  · simp [← he]
  exact mul_le_mul_of_nonneg_left (h x he) he.le

theorem eq_on_pos (P : ModuleSAT.Dist X) (h : ∀ x, 0 < P x → f x = g x) :
    P.E f = P.E g :=
  le_antisymm (on_pos P (fun x hx => (h x hx).le)) (on_pos P (fun x hx => (h x hx).ge))

theorem markov (P : ModuleSAT.Dist X) (h : ∀ x, 0 ≤ f x) (hb : 0 < b)
    (hu : ∀ x, F x → b ≤ f x) : chance P F ≤ P.E f / b := by
  rw [le_div_iff₀ hb, chance,← P.right]
  apply P.mono
  intro x
  by_cases hx : F x
  · simpa [mask,hx] using hu x hx
  simp [mask,hx,h x]

theorem l1_center (P : ModuleSAT.Dist X) {f : X → ℝ}
    (h : P.E (fun x => f x ^ 2) ≤ (P.E f)^2+a) :
    P.E (fun x => |f x-P.E f|) ≤ √a := by
  apply le_sqrt_of_sq_le
  refine (P.jensen_sq _).trans ?_
  simp only [sq_abs,P.square]
  linarith

theorem iid_l1 (P : ModuleSAT.Dist X) {f : Config X m → ℝ}
    (h : ∀ x i t, |f x - f (Function.update x i t)| ≤ b) :
    (iid P m).E (fun x => |f x-(iid P m).E f|) ≤ √(m*b^2) :=
  l1_center _ (iid_variance P h)

end
end ModuleSAT

