module
public import UE.PairInsertion

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {k n m l j : ℕ} {a c b p s y z ε δ : ℝ}

namespace Cycle
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]

variable (hv : Fintype.card V = n+2) (I : Positions n) (u : Pair V)
    (x : Table (Fin n) n 3) (z : Fin 2 → Fin n)


theorem attach_core {S : Finset (Fin n)} (hs : core x S) (hz : ∀ i, z i ∈ S) :
    core (attach hv I u x z) (enlarged hv u S) := by
  intro v hv'
  rcases (mem_filter.mp hv').2 with ⟨i,rfl⟩|⟨a,ha,rfl⟩
  · have ht (h : Fin 2) : touches (attach hv I u x z) (enlarged hv u S) (u i) (I h) := by
      rw [touches,attached]
      constructor
      · intro j; unfold triple; split_ifs <;> simp [hz]
      · fin_cases i
        · exact ⟨0,rfl⟩
        · exact ⟨1,rfl⟩
    exact ⟨_,_,I.injective.ne (by decide : (0:Fin 2) ≠ 1),ht 0,ht 1⟩
  · have ht (j) (hj : touches x S a j) :
        touches (attach hv I u x z) (enlarged hv u S) (rest hv u a) (unused I j) := by
      rw [touches,unaffected]
      obtain ⟨h,h'⟩ := hj.2
      exact ⟨fun i => (rest_in ..).mpr (hj.1 i), h, congrArg _ h'⟩
    obtain ⟨i,j,hij,hi,hj⟩ := hs a ha
    exact ⟨_,_,(rest_injective (Fintype.card_fin _) I).ne hij,ht i hi,ht j hj⟩

abbrev Sym3 := Equiv.Perm (Fin 3)
def transposition : Sym3 := Equiv.swap 0 1

theorem swap_twice : transposition * transposition = 1 := by
  ext i
  simp [transposition]

theorem swap_nontrivial : transposition ≠ 1 := by
  intro h
  have hh := DFunLike.congr_fun h 0
  simp [transposition] at hh

def assignment (u : Pair V) (v : V) : Sym3 :=
  if v ∈ Set.range u then transposition else 1

omit [Fintype V] in
@[simp] theorem value_pair (i : Fin 2) : assignment u (u i) = transposition :=
  ite_eq_left ⟨_,rfl⟩

@[simp] theorem value_residual (i : Fin n) : assignment u (rest hv u i) = 1 := by
  apply ite_eq_right
  rintro ⟨h,hh⟩
  exact rest_ne hv u i h hh.symm

def groupChecks : Rules Sym3 Unit 3 :=
  ⟨uniformLaw Unit,fun _ => Predicate.productRow 1, fun _ => Predicate.product_ue 1⟩

theorem flipped (b : Config Unit (n+2)) :
    solves groupChecks (attach hv I u x z,b) (assignment u) := by
  intro i
  change Predicate.productRow 1 (assignment u ∘ attach hv I u x z i)
  rcases by_cases_pair (Fintype.card_fin _) I i with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [attached]
    change assignment u (u 0) * (assignment u (u 1) * (assignment u (rest hv u (z j)) * 1)) = 1
    rw [value_pair,value_pair,value_residual,mul_one,mul_one,swap_twice]
  · change Predicate.productRow 1 (assignment u ∘ attach hv I u x z (unused I j))
    rw [unaffected]
    simp [Predicate.productRow,List.ofFn_succ]

/-- A nonconstant solution even on the intersection of the largest optimizer
with the 2-core. Membership in a core subset suffices for the latter. -/
def exception (y : Table V m 3) :=
  ∃ (S : Finset V) (v : V → Sym3), core y S ∧ S ⊆ backbone y ∧
    (∀ b, solves groupChecks (y,b) v) ∧ ∃ a ∈ S, ∃ d ∈ S, v a ≠ v d

def headPair (r : Row V 3) : V × V := (r 0,r 1)

def witness (I : Positions n) (y : Table V (n+2) 3) :=
  clean y ∧ exception y ∧ (∀ i, headPair (y (I i)) = headPair (y (I 0))) ∧
    ∀ j, y j 0 = y (I 0) 0 → ∃ i, j = I i

theorem attach_witness {S : Finset (Fin n)} (hx : clean x) (hs : core x S)
    (he : score x S = hall 1 x) (hz : ∀ i, z i ∈ S) :
    witness I (attach hv I u x z) := by
  refine ⟨attach_clean hv I u x z hx,
    ⟨enlarged hv u S,assignment u,attach_core hv I u x z hs hz,
      mem_backbone _ (maximal_lift hv I u x z he hz),flipped hv I u x z,
        u 0,pair_in ..,rest hv u (z 0),(rest_in ..).mpr (hz 0),?_⟩,?_,?_⟩
  · rw [value_pair,value_residual]
    exact swap_nontrivial
  · intro i; rw [attached, attached]; rfl
  · intro j hj
    rcases by_cases_pair (Fintype.card_fin _) I j with h|⟨i,rfl⟩
    · exact h
    · change attach hv I u x z (unused I i) 0 = _ at hj
      rw [unaffected,attached] at hj
      exact False.elim (rest_ne hv u _ 0 hj)


abbrev Residual (n : ℕ) := {x : Table (Fin n) n 3 // clean x ∧ large x}

def chosen (Y : Residual n) := Y.2.2.choose

def Extensions (n : ℕ) := Σ Y : Residual n, (Fin 2 → ↥(chosen Y))

def injectWitness (Z : Pair V × Extensions n) :
    {y : Table V (n+2) 3 // witness I y} :=
  ⟨attach hv I Z.1 Z.2.1.1 (fun i => (Z.2.2 i).1),
    attach_witness hv I Z.1 _ _ Z.2.1.2.1 Z.2.1.2.2.choose_spec.1
      Z.2.1.2.2.choose_spec.2.1 (fun i => (Z.2.2 i).2)⟩

theorem injective_witness : Function.Injective (injectWitness hv I) := by
  rintro ⟨u,Y,z⟩ ⟨v,Z,w⟩ h
  obtain ⟨hu,hx,hz⟩ := attach_inj hv I u Y.val (fun i => (z i).val)
    (v := v) (y := Z.val) (w := fun i => (w i).val) (congrArg Subtype.val h)
  have := Subtype.ext hx
  subst v Z
  have hw : z = w := funext fun i => Subtype.ext (congrFun hz i)
  rw [hw]

end Cycle

