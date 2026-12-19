module
public import ModuleSAT.Forecast

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {L M : Kernel G n} {P Q : Ensemble G n} {R : Row G F k n} {v : Fin k → Fin n} {p : Fin n} {u : List (AddSubgroup G)}

def rectangle (U : Fin n → AddSubgroup G) : Kernel G n :=
  AddSubgroup.pi Set.univ U

omit [Finite G] in
@[simp] theorem mem_rectangle {U : Fin n → AddSubgroup G} {x : Config G n} :
    x ∈ rectangle U ↔ ∀ i, x i ∈ U i := by
  simp [rectangle,AddSubgroup.mem_pi]

def boxIso (U : Fin n → AddSubgroup G) : rectangle U ≃ (∀ i, U i) where
  toFun x i := ⟨x.val i,mem_rectangle.mp x.property i⟩
  invFun y := ⟨fun i => (y i).val,mem_rectangle.mpr fun i => (y i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem rectangle_size (U : Fin n → AddSubgroup G) :
    hsize (rectangle U) = ∑ i, hsize (U i) := by
  unfold hsize
  rw [Nat.card_congr (boxIso U),Nat.card_pi,Nat.cast_prod,Real.log_prod]
  intro i _
  exact_mod_cast (Nat.card_pos (α := ↥(U i))).ne'

omit [Finite G] in
theorem rectangle_proj (U : Fin n → AddSubgroup G) (p : Fin n) :
    proj (rectangle U) p = U p := by
  apply le_antisymm
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := AddSubgroup.mem_map.mp hy
    exact mem_rectangle.mp hx p
  intro y hy
  refine AddSubgroup.mem_map.mpr ⟨Pi.single p y,mem_rectangle.mpr ?_,by simp [coord]⟩
  intro q
  by_cases h : q = p
  · subst q; simpa
  simp [Pi.single_eq_of_ne h]

omit [Finite G] in
theorem rect_cut (U : Fin n → AddSubgroup G) (p : Fin n) (C : AddSubgroup G) :
    rectangle U ⊓ C.comap (coord p) =
      rectangle (fun i => U i ⊓ if i = p then C else ⊤) := by
  ext x
  simp only [AddSubgroup.mem_inf,mem_rectangle,AddSubgroup.mem_comap]
  constructor
  · rintro ⟨hx,he⟩ i
    refine ⟨hx i,?_⟩
    split
    · subst i; exact he
    exact AddSubgroup.mem_top _
  intro h
  exact ⟨fun i => (h i).1,by simpa [coord] using (h p).2⟩

omit [Finite G] in
theorem rect_top : rectangle (fun _ : Fin n => (⊤ : AddSubgroup G)) = ⊤ := by
  ext; simp

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem Dist.exists_of_pos (p : Dist X) {f : X → ℝ} (h : 0 < p.E f) :
    ∃ x, 0 < p x ∧ 0 < f x := by
  by_contra! hh
  have he := on_pos (g := fun _ => 0) p hh
  rw [Dist.const] at he
  exact h.not_ge he

theorem Dist.exists_image (p : Dist X) {f : X → Y} {y : Y} (h : 0 < p.image f y) :
    ∃ x, 0 < p x ∧ f x = y := by
  rw [← Dist.test,Dist.image_E] at h
  obtain ⟨x,hx,hf⟩ := p.exists_of_pos h
  refine ⟨x,hx,?_⟩
  by_contra hn
  rw [drop hn] at hf
  exact lt_irrefl _ hf

theorem join_pos {U : AddSubgroup G} (h : 0 < (μ ⊠ₘ ν) U) :
    ∃ S T, 0 < μ S ∧ 0 < ν T ∧ S ⊓ T = U := by
  rw [← Dist.test,join_E] at h
  obtain ⟨S,hs,hh⟩ := μ.exists_of_pos h
  obtain ⟨T,ht,he⟩ := ν.exists_of_pos hh
  refine ⟨S,T,hs,ht,?_⟩
  by_contra hn
  rw [drop hn] at he
  exact lt_irrefl _ he

end
end ModuleSAT

