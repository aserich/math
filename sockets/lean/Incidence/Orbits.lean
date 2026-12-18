module
public import Incidence.EdgeOrder

@[expose] public section
open Sockets Selection OnePool Finset Filter Real Topology
noncomputable section
namespace Codes.BEC.AR4JA
open Codes.Density Codes.Density.Xor


variable {ε : ℝ} {x : Point}

/-- Columns 3 and 5 have identical incident check lists. If one site
erased more frequently, all three corresponding incoming check messages
would erase less frequently. -/
theorem equal_sites (he : 0 < ε) (hx : x ∈ Cube 15) (h : T ε x = x) :
    site v w (noise ε) x 2 = site v w (noise ε) x 4 := by
  let y := response w x
  have hn (i) : 0 ≤ y i := (response_mem w hx).1 i
  have h2 : site v w (noise ε) x 2 = ε * (y 6 * (y 10 * y 11)) := by
    rw [site,← (bits_def 2).2.1,List.prod_toFinset _ (bits_def _).1,
      show bits 2 = [6,10,11] from rfl,show noise ε 2 = ε from rfl]
    simp [y]
  have h4 : site v w (noise ε) x 4 = ε * (y 8 * (y 13 * y 14)) := by
    rw [site,← (bits_def 4).2.1,List.prod_toFinset _ (bits_def _).1,
      show bits 4 = [8,13,14] from rfl,show noise ε 4 = ε from rfl]
    simp [y]
  rcases lt_trichotomy (site v w (noise ε) x 2) (site v w (noise ε) x 4) with hlt | hlt | hlt
  · have a : y 8 ≤ y 6 := reverse_site hx h (i:=6) (j:=8) rfl hlt
    have b : y 13 ≤ y 10 := reverse_site hx h (i:=10) (j:=13) rfl hlt
    have c : y 14 ≤ y 11 := reverse_site hx h (i:=11) (j:=14) rfl hlt
    rw [h2,h4] at hlt
    exact False.elim (hlt.not_ge (mul_le_mul_of_nonneg_left (mul_le_mul a
      (mul_le_mul b c (hn 14) (hn 10)) (mul_nonneg (hn 13) (hn 14)) (hn 6)) he.le))
  · exact hlt
  have a : y 6 ≤ y 8 := reverse_site hx h (i:=8) (j:=6) rfl hlt
  have b : y 10 ≤ y 13 := reverse_site hx h (i:=13) (j:=10) rfl hlt
  have c : y 11 ≤ y 14 := reverse_site hx h (i:=14) (j:=11) rfl hlt
  rw [h2,h4] at hlt
  exact False.elim (hlt.not_ge (mul_le_mul_of_nonneg_left (mul_le_mul a
    (mul_le_mul b c (hn 11) (hn 13)) (mul_nonneg (hn 10) (hn 11)) (hn 8)) he.le))

def orbit (i : Edge) : ℕ :=
  if i.val = 0 then 0 else if i.val < 3 then 1 else if i.val < 6 then 3
  else if i.val = 6 ∨ i.val = 8 then 6 else if i.val = 7 then 7
  else if i.val = 9 then 9 else if i.val = 12 then 12 else 10

theorem same_orbit : ∀ i j, orbit i = orbit j → i ≠ j →
    i ≠ 0 ∧ j ≠ 0 ∧ w i = w j ∧
    (v i = v j ∨ v i = 2 ∧ v j = 4 ∨ v j = 2 ∧ v i = 4) := by decide +kernel

theorem coalesce (he : 0 < ε) (hx : x ∈ Cube 15) (h : T ε x = x) :
    ∀ i j, orbit i = orbit j → x i = x j := by
  suffices hh : ∀ i j, orbit i = orbit j → x i ≤ x j from
    fun i j heq => le_antisymm (hh i j heq) (hh j i heq.symm)
  intro i j heq
  by_contra! hgt
  have hn : i ≠ j := by rintro rfl; exact lt_irrefl _ hgt
  obtain ⟨hi,hj,hs,hv⟩ := same_orbit i j heq hn
  have hl : site v w (noise ε) x (v i) = site v w (noise ε) x (v j) := by
    rcases hv with a|⟨a,b⟩|⟨a,b⟩
    · rw [a]
    · rw [a,b,equal_sites he hx h]
    rw [a,b,equal_sites he hx h]
  have hpos := mul_pos (sub_pos.mpr hgt)
    (positive_elsewhere he hx h ((hx.1 j).trans_lt hgt) hi hj)
  rw [← difference h hs hn,hl,sub_self] at hpos
  exact lt_irrefl _ hpos

end Codes.BEC.AR4JA
