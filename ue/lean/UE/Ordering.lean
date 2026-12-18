module
public import UE.Statement

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section

open scoped Classical
variable {A M V D : Type} [Fintype A] [Fintype M] [Fintype V] [Fintype D]
  {k n m l j q : ℕ} {a b c t r p s ε δ : ℝ} {W : Rules A M k}
variable [DecidableEq A] [DecidableEq V]

abbrev Slice (V : Type) (k : ℕ) := {S : Finset V // S.card = k}
abbrev Arrange (V : Type) (k : ℕ) := (S : Slice V k) → (Fin k ≃ S.val)

def arrange (V : Type) (k : ℕ) : Arrange V k :=
  fun S => Fintype.equivOfCardEq (by rw [Fintype.card_coe,S.2,Fintype.card_fin])

omit [DecidableEq V] in
theorem slice_ne (hk : k ≤ Fintype.card V) : Nonempty (Slice V k) :=
  Fintype.card_pos_iff.mp (by rw [Fintype.card_finset_len];exact Nat.choose_pos hk)

omit [DecidableEq V] in
theorem inj_ne (hk : k ≤ Fintype.card V) : Nonempty (Fin k ↪ V) :=
  Function.Embedding.nonempty_of_card_le (by simpa)

def layout (b : Arrange V k) (S : Slice V k) : Fin k ↪ V :=
  ⟨fun i => (b S i).1,fun _ _ h => (b S).injective (Subtype.ext h)⟩

omit [Fintype V] [DecidableEq V] in
theorem in_layout (b : Arrange V k) (S : Slice V k) (g : Equiv.Perm (Fin k)) (x : V) :
    x ∈ S.val ↔ ∃ i, layout b S (g i) = x := by
  constructor
  · intro hx
    refine ⟨g.symm ((b S).symm ⟨x,hx⟩),?_⟩
    rw [Equiv.apply_symm_apply]
    exact congrArg Subtype.val ((b S).apply_symm_apply ⟨x,hx⟩)
  rintro ⟨i,rfl⟩
  exact (b S (g i)).2

def present (b : Arrange V k) : Slice V k × Equiv.Perm (Fin k) ≃ (Fin k ↪ V) := by
  let f (z : Slice V k × Equiv.Perm (Fin k)) := z.2.toEmbedding.trans (layout b z.1)
  apply Equiv.ofBijective f
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,?_⟩
  · rintro ⟨S,g⟩ ⟨T,h⟩ he
    have hu (i : Fin k) : layout b S (g i) = layout b T (h i) :=
      congrArg (fun x : Fin k ↪ V => x i) he
    have hl : S = T := by
      ext x
      rw [in_layout b S g,in_layout b T h]
      simp_rw [hu]
    subst T
    exact Prod.ext rfl (Equiv.ext fun i => (layout b S).injective (hu i))
  rw [Fintype.card_prod,Fintype.card_finset_len,Fintype.card_perm,Fintype.card_embedding_eq,
    Fintype.card_fin,Nat.descFactorial_eq_factorial_mul_choose,mul_comm]

omit [DecidableEq V] in
theorem uniform_product [Nonempty V] [Nonempty D] (f : V × D → ℝ) :
    (uniformLaw (V × D)).E f = (uniformLaw V).E (fun x => (uniformLaw D).E fun y => f (x,y)) := by
  simp only [uniformLaw,Dist.uniform_E,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,
    ← Finset.sum_div,div_div]
  ring

omit [DecidableEq V] in
theorem ordered [Nonempty (Slice V k)] [Nonempty (Fin k ↪ V)] (b : Arrange V k)
    (f : (Fin k ↪ V) → ℝ) :
    (uniformLaw (Fin k ↪ V)).E f =
    (uniformLaw (Slice V k)).E fun S => (uniformLaw (Equiv.Perm (Fin k))).E fun g =>
      f (g.toEmbedding.trans (layout b S)) := by
  rw [← Dist.uniform_comp (present b),uniform_product]
  rfl

end
end UE

