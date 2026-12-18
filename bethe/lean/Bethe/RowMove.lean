module
public import Bethe.Columns

@[expose] public section
namespace Bethe.Cube
noncomputable section
open Real Finset
open scoped Classical

variable {I : Type} [Fintype I] {m n : ℕ} {i j : Fin m}
    {X Y : Fin m → I → Bool} {F : (I → Bool) → ℝ}

def pair (Y : Fin m → I → Bool) (i j k : Fin m) :=
  if k = i then Y i ⊔ Y j else if k = j then Y i ⊓ Y j else Y k

def aligned (X Y : Fin m → I → Bool) :=
  ∀ a, count (columns X a) = count (columns Y a)

def grade (X : Fin m → I → Bool) :=
  ∑ a, ∑ i : Fin m, if X i a then i.val else 0

omit [Fintype I] in
theorem pair_left (Y : Fin m → I → Bool) (i j : Fin m) :
    pair Y i j i = Y i ⊔ Y j := by simp [pair]

omit [Fintype I] in
theorem pair_right (Y : Fin m → I → Bool) (h : i ≠ j) :
    pair Y i j j = Y i ⊓ Y j := by simp [pair,h.symm]

omit [Fintype I] in
theorem other (Y : Fin m → I → Bool) (i j : Fin m)
    {k : Fin m} (hk : k ∈ (univ.erase i).erase j) :
    pair Y i j k = Y k := by
  rw [pair,ite_eq_right (mem_erase.mp (mem_erase.mp hk).2).1,ite_eq_right (mem_erase.mp hk).1]

omit [Fintype I] in
theorem product_increases (hF : 0 ≤ F) (hl : LSM F) (Y : Fin m → I → Bool) (h : i ≠ j) :
    (∏ k, F (Y k)) ≤ ∏ k, F (pair Y i j k) := by
  have he : j ∈ (univ.erase i) := mem_erase.mpr ⟨h.symm,mem_univ _⟩
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ _ he,
    ← mul_prod_erase _ (fun k => F (pair Y i j k)) (mem_univ i),
    ← mul_prod_erase _ _ he,← mul_assoc,← mul_assoc (F (pair Y i j i)),pair_left,pair_right _ h]
  rw [mul_comm (F (Y i ⊔ Y j))]
  exact mul_le_mul_of_nonneg_right (hl (Y i) (Y j)) (prod_nonneg fun k _ => hF (Y k)) |>.trans_eq
    (congrArg (_ * ·) (prod_congr rfl fun k hk => congrArg F (other Y i j hk).symm))

omit [Fintype I] in
theorem split_sum (Y : Fin m → I → Bool) (h : i ≠ j) (f : Fin m → (I → Bool) → ℕ) :
    (∑ k, f k (pair Y i j k)) =
      f i (Y i ⊔ Y j) + f j (Y i ⊓ Y j) + ∑ k ∈ (univ.erase i).erase j, f k (Y k) := by
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ _
    (show j ∈ univ.erase i from mem_erase.mpr ⟨h.symm,mem_univ _⟩),pair_left,pair_right _ h,
    ← add_assoc]
  exact congrArg (_ + ·) (sum_congr rfl fun k hk => congrArg (f k) (other Y i j hk))

omit [Fintype I] in
theorem pair_aligned (Y : Fin m → I → Bool) (h : i ≠ j) : aligned Y (pair Y i j) := by
  intro a
  rw [count_eq,count_eq]
  unfold columns
  rw [split_sum Y h (fun _ z => if z a then 1 else 0),← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase _ _ (show j ∈ univ.erase i from mem_erase.mpr ⟨h.symm,mem_univ _⟩),← add_assoc]
  simp only [Pi.sup_apply,Pi.inf_apply]
  congr 1
  exact (by decide : ∀ a b : Bool, (if a then 1 else 0) + (if b then 1 else 0) =
    (if a ⊔ b then 1 else 0) + (if a ⊓ b then 1 else 0)) (Y i _) (Y j _)

theorem grade_decreases (h : i < j) (hbad : ¬ Y j ≤ Y i) :
    grade (pair Y i j) < grade Y := by
  have he (a : I) : (∑ k, if pair Y i j k a then k.val else 0) +
      (if Y i a then i.val else 0) + (if Y j a then j.val else 0) =
      (∑ k, if Y k a then k.val else 0) +
      (if (Y i a ⊔ Y j a) then i.val else 0) + (if (Y i a ⊓ Y j a) then j.val else 0) := by
    rw [split_sum Y h.ne (fun k z => if z a then k.val else 0),
      ← add_sum_erase univ (fun k => if Y k a then k.val else 0) (mem_univ i),
      ← add_sum_erase _ _ (show j ∈ univ.erase i from mem_erase.mpr ⟨h.ne',mem_univ _⟩)]
    simp only [Pi.sup_apply,Pi.inf_apply]
    omega
  have hij := Fin.lt_def.mp h
  apply sum_lt_sum
  · intro a _
    have ha := he a
    cases h₁ : Y i a <;> cases h₂ : Y j a <;> simp [h₁,h₂] at ha <;> omega
  change ¬∀ a, Y j a ≤ Y i a at hbad
  push Not at hbad
  obtain ⟨a,ha⟩ := hbad
  refine ⟨a,mem_univ _,?_⟩
  have hb := he a
  have ht := (by decide : ∀ a b : Bool, a < b → a = false ∧ b = true) _ _ ha
  simp [ht.1,ht.2] at hb
  omega

end
end Bethe.Cube
