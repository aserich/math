module
public import UE.Injections

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section

open scoped Classical
variable {A M V D : Type} [Fintype A] [Fintype M] [Fintype V] [Fintype D]
  {k n m l j q : ℕ} {a b c t r p s ε δ : ℝ} {W : Rules A M k}
variable [DecidableEq A] [DecidableEq V]

abbrev Catalogue (q k : ℕ) :=
  {S : Finset (Row (Fin q) k) // Complete (fun u => u ∈ S)}

variable [NeZero q]

def residue (k : ℕ) (b : Fin q) : Catalogue q k := by
  refine ⟨univ.filter (fun u => ∑ i, u i = b),?_⟩
  intro i x
  simp only [mem_filter,mem_univ,true_and,sum_update_of_mem (mem_univ i)]
  exact ⟨_,sub_add_cancel b _,fun _ h => eq_sub_of_add_eq h⟩

instance catalogue_ne : Nonempty (Catalogue q k) := ⟨residue k 0⟩

def entire (q k : ℕ) [NeZero q] : Rules (Fin q) (Catalogue q k) k :=
  ⟨uniformLaw _, fun C x => x ∈ C.val, fun C => C.2⟩

theorem no_constant (hq : 2 ≤ q) (k : ℕ) : ¬∃ c, (entire q k).common c := by
  rintro ⟨c,hc⟩
  have : Nontrivial (Fin q) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin];omega)
  obtain ⟨d,hd⟩ := exists_ne (∑ _ : Fin k, c)
  have ht := hc (residue k d) (show (0:ℝ) < (Fintype.card (Catalogue q k):ℝ)⁻¹ by positivity)
  exact hd (mem_filter.mp ht).2.symm

omit [NeZero q] [Fintype A] [DecidableEq A] in
theorem moving_slot (g : Equiv.Perm (Fin k)) (i : Fin k) (x : Row A k) (a : A) :
    Function.update x i a ∘ g = Function.update (x ∘ g) (g.symm i) a := by
  funext j
  by_cases h : j = g.symm i
  · subst j; simp
  simp [Function.update_of_ne h,Function.update_of_ne (mt g.eq_symm_apply.mpr h)]

omit [NeZero q] in
def rotate (g : Equiv.Perm (Fin k)) (C : Catalogue q k) : Catalogue q k := by
  refine ⟨univ.filter (fun u => u ∘ g ∈ C.val),?_⟩
  intro i x
  simp only [mem_filter,mem_univ,true_and,moving_slot]
  exact C.2 (g.symm i) (x ∘ g)

omit [NeZero q] in
theorem unrotate (g : Equiv.Perm (Fin k)) (C : Catalogue q k) :
    rotate g.symm (rotate g C) = C := by
  apply Subtype.ext
  ext u
  simp [rotate,Function.comp_def]

omit [NeZero q] in
def turn (g : Equiv.Perm (Fin k)) : Equiv.Perm (Catalogue q k) :=
  ⟨rotate g,rotate g.symm,unrotate g,unrotate g.symm⟩

theorem turn_test (g : Equiv.Perm (Fin k)) (C : Catalogue q k) (u : Row (Fin q) k) :
    (entire q k).test (turn g C) u ↔ (entire q k).test C (u ∘ g) := by
  change u ∈ (rotate g C).val ↔ _
  exact (mem_filter.trans (and_iff_right (mem_univ _)))

end
end UE

