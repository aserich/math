module
public import UE.Groups

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {k n m l j : ℕ} {a c b p s y z ε δ : ℝ}

namespace Wiring


abbrev Sym := Equiv.Perm (Fin 3)
abbrev F := Fin 6
abbrev Word := Fin 3 → F
abbrev Label := Fin 3 × Fin 2
abbrev Diagram := Equiv.Perm Label

/-- Lexicographic order of one-line representations. -/
def code : F → Sym
  | 0 => 1
  | 1 => Equiv.swap 1 2
  | 2 => Equiv.swap 0 1
  | 3 => Equiv.swap 0 1 * Equiv.swap 1 2
  | 4 => Equiv.swap 1 2 * Equiv.swap 0 1
  | _ => Equiv.swap 0 2

theorem code_lex :
    ∀ a b : F, a < b → code a 0 < code b 0 ∨
      (code a 0 = code b 0 ∧ code a 1 < code b 1) := by decide

theorem code_bijective : Function.Bijective code := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
  · have h (a b) (ha : a < b) : code a ≠ code b := by
      intro hh
      have := code_lex a b ha
      simp [hh] at this
    intro a b he
    rcases lt_trichotomy a b with hl|hl|hl
    · exact False.elim (h a b hl he)
    · exact hl
    exact False.elim (h b a hl he.symm)
  simp [F,Sym,Fintype.card_perm];rfl

def accepted (a b c : F) := code a * code b * code c = code 1

theorem mult_ue : Complete (fun v : Word => accepted (v 0) (v 1) (v 2)) := by
  intro i v
  obtain ⟨g,hg,hu⟩ := Predicate.product_ue (code 1) i (code ∘ v)
  obtain ⟨a,rfl⟩ := code_bijective.2 g
  have he (d : F) : Predicate.productRow (code 1) (Function.update (code ∘ v) i (code d)) ↔
      accepted (Function.update v i d 0) (Function.update v i d 1) (Function.update v i d 2) := by
    have hh : Function.update (code ∘ v) i (code d) = code ∘ Function.update v i d := by
      funext j
      by_cases hj : j = i <;> simp [hj]
    rw [hh]
    simp [Predicate.productRow,accepted,List.ofFn_succ,mul_assoc]
  exact ⟨a,(he a).mp hg,fun d hd => code_bijective.1 (hu _ ((he d).mpr hd))⟩

theorem sum_ue : Complete (fun v : Word => ∑ i, v i = 4) := by
  intro i v
  simp only [sum_update_of_mem (mem_univ i)]
  exact ⟨_,sub_add_cancel _ _, fun _ h => eq_sub_of_add_eq h⟩

def good (p : Fin 3 → Fin 3) (v : Word) :=
  accepted (v (p 0)) (v (p 1)) (v (p 2)) ∧
  (∑ i, v i) + (∑ i, v i) - (∑ i, v (p i)) = 4

def first (w : Diagram) (i : Fin 3) := (w (i,0)).1
def second (w : Diagram) (i : Fin 3) := (w (i,1)).1

def satisfies (w : Diagram) (v : Word) :=
  accepted (v (first w 0)) (v (first w 1)) (v (first w 2)) ∧ (∑ i, v (second w i)) = 4

theorem flatten (w : Diagram) (v : Word) : satisfies w v ↔ good (first w) v := by
  have he := Equiv.sum_comp w (fun i => v i.1)
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two,sum_add_distrib] at he
  change (∑ i, v (first w i)) + (∑ i, v (second w i)) = _ at he
  rw [good,← he,add_sub_cancel_left]
  rfl

instance check (a b c : F) : Decidable (accepted a b c) := by unfold accepted; infer_instance

set_option maxHeartbeats 600000 in
theorem latin_test :
    ∀ b c : F, accepted (4 - (b+c)) b c ↔ b = 4 ∧ c = 4 := by decide


def shape (s : Fin 3) (i : Fin 3) : Fin 3 := if i = s then 0 else 2

def probe (s : Fin 3) (a c : F) :=
  match s with
    | 0 => accepted a c c
    | 1 => accepted c a c
    | _ => accepted c c a

instance decideProbe (s : Fin 3) (a c : F) : Decidable (probe s a c) := by
  refine Fin.cases (check a c c) (fun i => ?_) s
  refine Fin.cases (check c a c) (fun j => ?_) i
  exact Fin.cases (check c c a) (fun j => Fin.elim0 j) j

def special : Fin 3 → F
  | 0 => 4
  | 1 => 5
  | _ => 3

set_option maxHeartbeats 600000 in
theorem double_test :
    ∀ (s : Fin 3) (b c : F), probe s (4 - (b+b)) c ↔
      (b = 1 ∨ b = 4) ∧ c = special s := by
  intro s
  fin_cases s <;> decide

def triple (a b c : F) (i : Fin 3) : F :=
  if i = 0 then a else if i = 1 then b else c

theorem triple_ext (v : Word) (a b c : F) :
    v = triple a b c ↔ v 0 = a ∧ v 1 = b ∧ v 2 = c := by
  constructor
  · intro h; rw [h];exact ⟨rfl,rfl,rfl⟩
  rintro ⟨rfl,rfl,rfl⟩
  funext i; fin_cases i <;> rfl

theorem latin_solutions (v : Word) : good id v ↔ v = triple 2 4 4 := by
  have hh : ∑ i, v i = v 0 + (v 1 + v 2) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_two];rfl
  simp only [good,id_eq,add_sub_cancel_right,hh,triple_ext]
  constructor
  · rintro ⟨h,h'⟩
    have hc := eq_sub_of_add_eq h'
    rw [hc,latin_test] at h
    exact ⟨by rw [hc,h.1,h.2]; rfl,h⟩
  rintro ⟨ha,hb,hc⟩
  rw [ha,hb,hc]
  decide

theorem double_equiv (s : Fin 3) (v : Word) :
    good (shape s) v ↔ probe s (v 0) (v 2) ∧ v 0 + (v 1 + v 1) = 4 := by
  unfold good
  refine and_congr ?_ ?_
  · fin_cases s <;> rfl
  apply Eq.congr_left
  fin_cases s <;> simp [Fin.sum_univ_succ, shape] <;> abel

theorem double_solutions (s : Fin 3) (v : Word) :
    good (shape s) v ↔ v = triple 2 1 (special s) ∨ v = triple 2 4 (special s) := by
  rw [double_equiv,triple_ext,triple_ext]
  constructor
  · rintro ⟨h,h'⟩
    have hc := eq_sub_of_add_eq h'
    rw [hc,double_test] at h
    obtain ⟨hb|hb,hs⟩ := h
    · exact .inl ⟨by rw [hc,hb];rfl,hb,hs⟩
    exact .inr ⟨by rw [hc,hb];rfl,hb,hs⟩
  rintro (⟨ha,hb,hc⟩|⟨ha,hb,hc⟩) <;> rw [ha,hb,hc] <;> fin_cases s <;> decide


def swapped : Diagram := Equiv.swap (1,0) (2,1)

theorem example_original (v : Word) :
    satisfies 1 v ↔ v = triple 2 4 4 := (flatten _ v).trans (latin_solutions v)

theorem example_swapped (v : Word) :
    satisfies swapped v ↔ v = triple 2 1 4 ∨ v = triple 2 4 4 := by
  rw [flatten,show first swapped = shape 0 by funext i; fin_cases i <;> rfl]
  exact double_solutions 0 v

/-- At time zero all prices vanish. Under first-slot tie breaking the
indicator of the selected slot is unchanged on each labeled occurrence. -/
theorem one_round (i : Label) : (swapped i).1 = 0 ↔ i.1 = 0 := by
  rcases i with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> decide

end Wiring

