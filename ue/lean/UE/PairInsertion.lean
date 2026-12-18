module
public import UE.CoreSize
public import UE.Groups

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {k n m l j : ℕ} {a c b p s y z ε δ : ℝ}

namespace Cycle
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]


abbrev Pair (X : Type) := Fin 2 ↪ X
abbrev Positions (n : ℕ) := Pair (Fin (n+2))

def extend (hv : Fintype.card V = n+2) (u : Pair V) : Fin 2 ⊕ Fin n ≃ V :=
  let e := Equiv.ofInjective u u.injective
  let f : Fin n ≃ ↥(Set.range u)ᶜ := Fintype.equivOfCardEq (by
    rw [Fintype.card_compl_set, ← Fintype.card_congr e,Fintype.card_fin,Fintype.card_fin,hv]
    omega)
  (Equiv.sumCongr e f).trans (Equiv.sumCompl (fun v => v ∈ Set.range u))

def rest (hv : Fintype.card V = n+2) (u : Pair V) (i : Fin n) :=
  extend hv u (.inr i)

def place (I : Positions n) := extend (Fintype.card_fin _) I

def unused (I : Positions n) := rest (Fintype.card_fin _) I

@[simp] theorem extend_pair (hv : Fintype.card V = n+2) (u : Pair V) (i : Fin 2) :
    extend hv u (.inl i) = u i := rfl
@[simp] theorem place_pair (I : Positions n) (i : Fin 2) : place I (.inl i) = I i := rfl
@[simp] theorem place_rest (I : Positions n) (j : Fin n) : place I (.inr j) = unused I j := rfl

theorem rest_injective (hv : Fintype.card V = n+2) (u : Pair V) :
    Function.Injective (rest hv u) := fun _ _ h => Sum.inr.inj ((extend hv u).injective h)

@[simp] theorem rest_ne (hv : Fintype.card V = n+2) (u : Pair V) (i : Fin n) (j : Fin 2) :
    rest hv u i ≠ u j :=
  (extend hv u).injective.ne (by simp : (Sum.inr i : Fin 2 ⊕ Fin n) ≠ Sum.inl j)

theorem by_cases_pair (hv : Fintype.card V = n+2) (u : Pair V) (v : V) :
    (∃ i, v = u i) ∨ ∃ i, v = rest hv u i := by
  obtain ⟨i|i,hi⟩ := (extend hv u).surjective v
  · exact .inl ⟨i,hi.symm⟩
  · exact .inr ⟨i,hi.symm⟩

def triple (u : Pair V) (v : V) (j : Fin 3) : V :=
  if j = 0 then u 0 else if j = 1 then u 1 else v

omit [Fintype V] [DecidableEq V] in
theorem triple_inj (u : Pair V) {v : V} (hv : ∀ i, v ≠ u i) :
    Function.Injective (triple u v) := by
  have h0 := hv 0
  have h1 := hv 1
  have hh := u.injective.ne (show (0:Fin 2) ≠ 1 by decide)
  intro i j
  fin_cases i <;> fin_cases j <;> simp [triple,h0,h1,hh,h0.symm,h1.symm,hh.symm]

def attach (hv : Fintype.card V = n+2) (I : Positions n) (u : Pair V)
    (x : Table (Fin n) n 3) (z : Fin 2 → Fin n) : Table V (n+2) 3 :=
  fun i => Sum.elim (fun h => triple u (rest hv u (z h))) (fun j => rest hv u ∘ x j)
    ((place I).symm i)

variable (hv : Fintype.card V = n+2) (I : Positions n) (u : Pair V)
    (x : Table (Fin n) n 3) (z : Fin 2 → Fin n)

@[simp] theorem attached : ∀ i, attach hv I u x z (I i) = triple u (rest hv u (z i)) := by
  intro i
  change attach hv I u x z (place I (.inl i)) = _
  rw [attach,Equiv.symm_apply_apply]
  rfl

@[simp] theorem unaffected : ∀ i, attach hv I u x z (unused I i) = rest hv u ∘ x i := by
  intro i
  change attach hv I u x z (place I (.inr i)) = _
  rw [attach,Equiv.symm_apply_apply]
  rfl

theorem attach_clean (hx : clean x) : clean (attach hv I u x z) := by
  rintro i
  rcases by_cases_pair (Fintype.card_fin _) I i with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · rw [attached]
    exact triple_inj u (rest_ne hv u _)
  · change Function.Injective (attach hv I u x z (unused I j))
    rw [unaffected]
    exact (rest_injective hv u).comp (hx j)


theorem attach_inj {v : Pair V} {y : Table (Fin n) n 3} {w : Fin 2 → Fin n}
    (h : attach hv I u x z = attach hv I v y w) : u = v ∧ x = y ∧ z = w := by
  have h0 := congrFun h (I 0)
  rw [attached,attached] at h0
  have he : u = v := by
    ext i
    fin_cases i
    · exact congrFun h0 0
    · exact congrFun h0 1
  subst v
  refine ⟨rfl,?_,?_⟩
  · funext i j
    have hh := congrFun h (unused I i)
    rw [unaffected,unaffected] at hh
    exact (rest_injective hv u) (congrFun hh j)
  · funext i
    have hh := congrFun h (I i)
    rw [attached,attached] at hh
    exact (rest_injective hv u) (congrFun hh 2)

def pruned (T : Finset V) := univ.filter (fun i => rest hv u i ∈ T)

def enlarged (S : Finset (Fin n)) :=
  univ.filter (fun v => (∃ h, v = u h) ∨ ∃ i ∈ S, v = rest hv u i)

@[simp] theorem pair_in (S : Finset (Fin n)) (h : Fin 2) : u h ∈ enlarged hv u S :=
  mem_filter.mpr ⟨mem_univ _,Or.inl ⟨h,rfl⟩⟩

@[simp] theorem rest_in (S : Finset (Fin n)) (i : Fin n) :
    rest hv u i ∈ enlarged hv u S ↔ i ∈ S := by
  simp [enlarged,(rest_injective hv u).eq_iff]

@[simp] theorem prune_add (S : Finset (Fin n)) : pruned hv u (enlarged hv u S) = S := by
  ext i; simp [pruned]

theorem split_card (T : Finset V) :
    (T.card:ℝ) = (∑ i, token (u i) T) + ((pruned hv u T).card:ℝ) := by
  have hh : (T.card:ℝ) = ∑ v, token v T := by simp [token]
  rw [hh, ← (extend hv u).sum_comp (fun v => token v T), Fintype.sum_sum_type]
  congr 1
  simp [token, pruned, rest]
  rfl

theorem split_score (T : Finset V) :
    score (attach hv I u x z) T =
      score x (pruned hv u T) + ∑ i, (inside (triple u (rest hv u (z i))) T - token (u i) T) := by
  have hh (i : Fin n) : inside (rest hv u ∘ x i) T = inside (x i) (pruned hv u T) := by
    simp [inside,pruned]
  rw [score,score,internal_size,internal_size,← (place I).sum_comp
    (fun i => inside (attach hv I u x z i) T), Fintype.sum_sum_type,split_card hv u T]
  simp only [place_pair, place_rest,attached,unaffected,hh,sum_sub_distrib]
  ring

theorem maximal_lift {S : Finset (Fin n)} (hs : score x S = hall 1 x) (hz : ∀ i, z i ∈ S) :
    score (attach hv I u x z) (enlarged hv u S) = hall 1 (attach hv I u x z) := by
  have ha (i : Fin 2) : ∀ h, triple u (rest hv u (z i)) h ∈ enlarged hv u S := by
    intro h; unfold triple; split_ifs <;> simp [hz]
  apply le_antisymm (score_le _ _)
  rw [split_score,prune_add,hs]
  have hb (i : Fin 2) :
      inside (triple u (rest hv u (z i))) (enlarged hv u S) - token (u i) (enlarged hv u S) = 0 := by
    simp [inside,ha,token]
  simp only [hb, sum_const_zero,add_zero]
  apply peak_le
  intro T
  rw [← score_eq,split_score]
  refine (add_le_of_nonpos_right (sum_nonpos fun i _ => sub_nonpos.mpr ?_)).trans (score_le _ _)
  rw [inside]
  split
  next h =>
    have : u i ∈ T := by fin_cases i; exact h 0; exact h 1
    simp [token,this]
  next => unfold token; split <;> norm_num

end Cycle

