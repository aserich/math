module
public import Incidence.Overlap

@[expose] public section
open Selection Finset Filter Topology Real Sockets
open scoped Classical
noncomputable section
namespace Codes.Simple.ParallelPairs

variable {Y : Type} {n k d m j : ℕ} {tag : Fin k → Y}
  {v : Fin k → Fin d} {w : Fin k → Fin m}


def regularMass (tag : Fin k → Y) (v : Fin k → Fin d) (A : Finset (Occ n w)) :=
  if regular A then weight tag v A else 0
theorem regular_le (tag : Fin k → Y) (v : Fin k → Fin d) (A : Finset (Occ n w)) :
    0 ≤ regularMass tag v A ∧ regularMass tag v A ≤ weight tag v A := by
  unfold regularMass
  split <;> simp [weight_nn]

theorem extend_regular {A : Finset (Occ n w)} {p : Occ n w}
    (h : regular A) (hf : p.1 ∈ unused A) : regular (insert p A) := by
  intro i hi j hj he
  rcases mem_insert.mp hi with h1|h1 <;> rcases mem_insert.mp hj with h2|h2
  · exact h1.trans h2.symm
  · subst i; exact False.elim ((mem_sdiff.mp hf).2 (mem_image.mpr ⟨_,h2, he.symm⟩))
  · subst j; exact False.elim ((mem_sdiff.mp hf).2 (mem_image.mpr ⟨_,h1,he⟩))
  exact h h1 h2 he

theorem down (tag : Fin k → Y) (v : Fin k → Fin d) (A : Finset (Occ n w)) (p) :
    weight tag v (insert p A) ≤ weight tag v A := by
  apply Selection.Dist.mono
  intro e
  simp only [insert_subset_iff]
  split_ifs <;> first | exact le_rfl | exact zero_le_one | tauto

variable [DecidableEq Y]
variable (tag v) (A : Finset (Occ n w))
def lowerCoef (k n j : ℕ) := ((n-j:ℕ) : ℝ) * leftRate k n j
def upperCoef (n j : ℕ) := (n:ℝ) * rightRate n j

theorem fresh_step (hn : A.card+1 < n) :
    lowerCoef k n A.card * intensitySum tag v w * regularMass tag v A ≤
    ∑ p ∈ univ \ A, regularMass tag v (insert p A) := by
  let G := (unused A) ×ˢ (univ : Finset (Ports w))
  have hs : G ⊆ univ \ A := by
    intro p hp
    exact mem_sdiff.mpr ⟨mem_univ _,fun ha => (unused_off ha).1 (mem_product.mp hp).1⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => (regular_le _ _ _).1))
  by_cases ha : regular A
  · apply le_trans _ (sum_le_sum (s:=G)
      (f:=fun p => leftRate k n A.card * weight tag v A * intensity tag v p.2)
      (fun p hp => ?_))
    · rw [regularMass,ite_eq_left ha,sum_product]
      simp only [sum_const,nsmul_eq_mul]
      rw [← mul_sum]
      change _ ≤ (↑(unused A).card:ℝ) * (_ * intensitySum tag v w)
      have h := intensitySum_nn tag v w
      have hh := weight_nn tag v A
      have hL : 0 ≤ leftRate k n A.card := by unfold leftRate; positivity
      rw [lowerCoef,mul_assoc,mul_assoc,mul_comm (intensitySum _ _ _),← mul_assoc (leftRate _ _ _)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast unused_size A) (by positivity)
    have hf := (mem_product.mp hp).1
    rw [regularMass,ite_eq_left (extend_regular ha hf)]
    exact (fresh_increment tag v _ hf hn).1
  rw [regularMass,ite_eq_right ha,mul_zero]
  exact sum_nonneg fun _ _ => (regular_le _ _ _).1

def oldCharge (k n j : ℕ) (u l : ℝ) := u - l + overlapRate k n j * l
omit [DecidableEq Y] in
theorem charge_nn :
    0 ≤ oldCharge k n A.card (weight tag v A) (regularMass tag v A) := by
  have h := regular_le tag v A
  exact add_nonneg (sub_nonneg.mpr h.2) (mul_nonneg (by unfold overlapRate; positivity) h.1)

theorem majorant (hn : A.card+1 < n) (p : Occ n w) (hp : p ∉ A) :
    weight tag v (insert p A) ≤
      rightRate n A.card * weight tag v A * intensity tag v p.2 +
      if p.1 ∈ seen A then oldCharge k n A.card (weight tag v A) (regularMass tag v A) else 0 := by
  split
  next h =>
    have hw := weight_nn tag v A
    have hu := intensity_nn tag v p.2
    apply le_add_of_nonneg_of_le (by unfold rightRate; positivity)
    by_cases ha : regular A
    · simpa only [regularMass,ite_eq_left ha,oldCharge,sub_self,zero_add] using
        overlap tag v A ha h hp (by omega)
    simpa [regularMass,ha,oldCharge] using down tag v A p
  next h =>
    rw [add_zero]
    exact (fresh_increment tag v p (mem_sdiff.mpr ⟨mem_univ _,h⟩) hn).2


theorem extension_bound (hn : A.card+1 < n) :
    ∑ p ∈ univ \ A, weight tag v (insert p A) ≤
    upperCoef n A.card * intensitySum tag v w * weight tag v A +
    A.card * (Fintype.card (Ports w) : ℝ) *
      oldCharge k n A.card (weight tag v A) (regularMass tag v A) := by
  let c := oldCharge k n A.card (weight tag v A) (regularMass tag v A)
  let f (p : Occ n w) := rightRate n A.card * weight tag v A * intensity tag v p.2
  have hc : 0 ≤ c := charge_nn _ _ _
  have hh (p : Occ n w) : 0 ≤ f p := mul_nonneg
    (mul_nonneg (by unfold rightRate; positivity) (weight_nn _ _ _)) (intensity_nn _ _ _)
  apply le_trans (sum_le_sum (g:=fun p => f p + if p.1 ∈ seen A then c else 0)
    (fun p hp => majorant tag v A hn p (mem_sdiff.mp hp).2))
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun p _ _ =>
    add_nonneg (hh p) (by split;exact hc; exact le_rfl))).trans ?_
  rw [sum_add_distrib,Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply add_le_add
  · unfold f
    simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,← mul_sum]
    unfold intensitySum upperCoef
    exact le_of_eq (by ring)
  change (∑ x : Fin n, ∑ _y : Ports w, if x ∈ seen A then c else 0) ≤
    A.card * (Fintype.card (Ports w) : ℝ) * c
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  have h : ((seen A).card:ℝ) ≤ A.card := by exact_mod_cast (show (seen A).card ≤ A.card from card_image_le)
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  rw [← mul_assoc,mul_comm (Fintype.card _ : ℝ)]
  gcongr

end Codes.Simple.ParallelPairs
