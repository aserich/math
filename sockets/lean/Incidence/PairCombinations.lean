module
public import Incidence.PairStep

@[expose] public section
open Selection Finset Filter Topology Real Sockets
open scoped Classical
noncomputable section
namespace Codes.Simple.ParallelPairs

variable {Y : Type} {n k d m j : ℕ} {tag : Fin k → Y}
  {v : Fin k → Fin d} {w : Fin k → Fin m}


theorem choices {X : Type} [Fintype X] [DecidableEq X] (g : Finset X → ℝ) (j : ℕ) :
    (∑ A ∈ powersetCard j univ, ∑ p ∈ univ \ A, g (insert p A)) =
    (j+1:ℝ) * ∑ A ∈ powersetCard (j+1) univ, g A := by
  have he : (j+1:ℝ) * ∑ A ∈ powersetCard (j+1) univ, g A =
      ∑ A ∈ powersetCard (j+1) univ, ∑ _p ∈ A, g A := by
    rw [mul_sum]
    exact sum_congr rfl fun A ha => by
      rw [sum_const,nsmul_eq_mul,(mem_powersetCard.mp ha).2]
      push_cast; rfl
  rw [he,sum_sigma',sum_sigma']
  refine sum_bij' (fun u _ => ⟨insert u.2 u.1,u.2⟩)
    (fun u _ => ⟨u.1.erase u.2,u.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨A,p⟩ h
    obtain ⟨ha,hp⟩ := mem_sigma.mp h
    rw [mem_sigma]
    dsimp only at *
    exact ⟨mem_powersetCard.mpr ⟨subset_univ _,
      (card_insert_of_notMem (mem_sdiff.mp hp).2).trans
        (congrArg (· + 1) (mem_powersetCard.mp ha).2)⟩,mem_insert_self _ _⟩
  · rintro ⟨A,p⟩ h
    obtain ⟨ha,hp⟩ := mem_sigma.mp h
    rw [mem_sigma]
    dsimp only at *
    exact ⟨mem_powersetCard.mpr ⟨subset_univ _,
      by rw [card_erase_of_mem hp,(mem_powersetCard.mp ha).2]; rfl⟩,
      mem_sdiff.mpr ⟨mem_univ _,notMem_erase _ _⟩⟩
  · rintro ⟨A,p⟩ h
    dsimp only
    rw [erase_insert (mem_sdiff.mp (mem_sigma.mp h).2).2]
  · rintro ⟨A,p⟩ h
    dsimp only
    rw [insert_erase (mem_sigma.mp h).2]
  · exact fun _ _ => rfl

variable (tag v w)
def total (n j : ℕ) := ∑ A ∈ powersetCard j (univ : Finset (Occ n w)), weight tag v A
def freshTotal (n j : ℕ) := ∑ A ∈ powersetCard j (univ : Finset (Occ n w)), regularMass tag v A
theorem smaller (n j) : 0 ≤ freshTotal tag v w n j ∧ freshTotal tag v w n j ≤ total tag v w n j :=
  ⟨sum_nonneg fun _ _ => (regular_le _ _ _).1,sum_le_sum fun _ _ => (regular_le _ _ _).2⟩

theorem factorial (n j) : total tag v w n j =
    (wireLaw n tag).E fun e => ((events v w e).card.choose j : ℝ) := by
  unfold total weight
  rw [← Selection.Dist.sum]
  apply Selection.Dist.eq
  intro e
  have he : {A ∈ powersetCard j (univ : Finset (Occ n w)) | A ⊆ events v w e} = powersetCard j (events v w e) := by
    ext A; simp [mem_powersetCard,and_comm]
  rw [← sum_filter,he,sum_const,card_powersetCard]
  simp

variable [DecidableEq Y]

theorem fresh_bound (hn : j + 1 < n) :
    lowerCoef k n j * intensitySum tag v w * freshTotal tag v w n j ≤
      (j+1:ℝ) * freshTotal tag v w n (j+1) := by
  unfold freshTotal
  rw [← choices,mul_sum]
  apply sum_le_sum
  intro A ha
  have h := (mem_powersetCard.mp ha).2
  rw [← h]
  exact fresh_step _ _ _ (by omega)

theorem total_bound (hn : j + 1 < n) :
    (j+1:ℝ) * total tag v w n (j+1) ≤
    upperCoef n j * intensitySum tag v w * total tag v w n j +
    j * (Fintype.card (Ports w) : ℝ) *
      oldCharge k n j (total tag v w n j) (freshTotal tag v w n j) := by
  unfold total freshTotal oldCharge
  rw [← choices,mul_sum,← sum_sub_distrib,mul_sum,← sum_add_distrib,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro A ha
  have h := (mem_powersetCard.mp ha).2
  rw [← h]
  exact extension_bound _ _ _ (by omega)

end Codes.Simple.ParallelPairs
