module

public import MultiView.ManyResult

@[expose] public section

/-!
Explicit finite equations for the LP in the general theorem.
Only valid partitions index variables. At fixed V their number is a
constant. The proof checks the projection to the original tuple variables.
-/

namespace MultiView.Many.Program
open Finset
noncomputable section
open scoped Classical

variable {V I : Type*} [Fintype V] [LinearOrder V] [Fintype I] [DecidableEq I]

abbrev Legal (V : Type*) := {P : Part V // Split P}

abbrev Column (V I : Type*) := Tuple V I ⊕ (Tuple V I × Legal V)
abbrev Row (V I : Type*) := (V × I) ⊕ (Tuple V I × Finset V)

theorem columns (V I : Type*) [Fintype V] [LinearOrder V] [Fintype I] :
    Fintype.card (Column V I) =
      (Fintype.card I)^(Fintype.card V) * (1+Fintype.card (Legal V)) := by
  simp [Column, Tuple, mul_add]

theorem rows (V I : Type*) [Fintype V] [LinearOrder V] [Fintype I] :
    Fintype.card (Row V I) = Fintype.card V * Fintype.card I +
      (Fintype.card I)^(Fintype.card V) * 2^(Fintype.card V) := by
  simp [Row, Tuple]

/-- The empty block slot stores normalization. Every other block has
its own equality linking the tuple marginals to the partition marginals. -/
def coefficient : Row V I → Column V I → ℤ
  | .inl (v,i), .inl e => if e v = i then 1 else 0
  | .inl _, .inr _ => 0
  | .inr (y,B), .inl e => if B ≠ ∅ ∧ agreement y e = B then 1 else 0
  | .inr (y,B), .inr (y',P) =>
    if y' = y then (if B = ∅ then 1 else if B ∈ P.val then -1 else 0) else 0

def rhs : Row V I → ℤ
  | .inl _ => 1
  | .inr (_,B) => if B = ∅ then 1 else 0

omit [Fintype I] in
theorem small_coefficients (r : Row V I) (j : Column V I) : |coefficient r j| ≤ 1 := by
  rcases r with ⟨v,i⟩ | ⟨y,B⟩ <;> rcases j with e | ⟨y',P⟩ <;>
    simp only [coefficient] <;> (try split_ifs) <;> norm_num

def Accepts (x : Column V I → ℝ) : Prop :=
  (∀ j, 0 ≤ x j) ∧
    ∀ r, ∑ j, (coefficient r j:ℝ)*x j = (rhs r:ℝ)

def tupleMass (x : Column V I → ℝ) : Tuple V I → ℝ := fun e => x (.inl e)
def blockMass (x : Column V I → ℝ) (y : Tuple V I) (P : Legal V) := x (.inr (y,P))

theorem equations (x : Column V I → ℝ) :
    Accepts x ↔
    (∀ j, 0 ≤ x j) ∧
    (∀ a i, (∑ e, if e a = i then tupleMass x e else 0) = 1) ∧
    (∀ y, ∑ P, blockMass x y P = 1) ∧
    (∀ y B, B.Nonempty → (∑ e, if agreement y e = B then tupleMass x e else 0) =
      ∑ P : Legal V, if B ∈ P.val then blockMass x y P else 0) := by
  have hr (a : V) (i : I) :
      (∑ j, (coefficient (.inl (a,i)) j:ℝ)*x j) =
        ∑ e, if e a = i then tupleMass x e else 0 := by
    simp [Fintype.sum_sum_type,coefficient,tupleMass,ite_mul]
  have hn (y : Tuple V I) :
      (∑ j, (coefficient (.inr (y,∅)) j:ℝ)*x j) = ∑ P, blockMass x y P := by
    simp [Fintype.sum_sum_type, Fintype.sum_prod_type, coefficient,blockMass,ite_mul]
    rw [sum_comm]
    simp
  have hb (y : Tuple V I) (B : Finset V) (he : B ≠ ∅) :
      (∑ j, (coefficient (.inr (y,B)) j:ℝ)*x j) =
        (∑ e, if agreement y e = B then tupleMass x e else 0) -
        ∑ P : Legal V, if B ∈ P.val then blockMass x y P else 0 := by
    simp [Fintype.sum_sum_type, Fintype.sum_prod_type, coefficient, tupleMass, blockMass,
      he, ite_mul, sub_eq_add_neg, ← sum_neg_distrib]
    apply sum_congr rfl
    intro P _
    split <;> simp
  constructor
  · rintro ⟨hx,he⟩
    refine ⟨hx,fun a i => ?_,fun y => ?_,fun y B hB => ?_⟩
    · rw [← hr, he]
      simp [rhs]
    · rw [← hn, he]
      simp [rhs]
    · rw [← sub_eq_zero, ← hb y B hB.ne_empty, he]
      simp [rhs,hB.ne_empty]
  · rintro ⟨hx,h₁,h₂,h₃⟩
    refine ⟨hx,?_⟩
    rintro (⟨a,i⟩|⟨y,B⟩)
    · rw [hr,h₁]
      simp [rhs]
    · rcases B.eq_empty_or_nonempty with h|h
      · rw [h,hn,h₂]
        simp [rhs]
      · rw [hb y B h.ne_empty,h₃ _ _ h,sub_self]
        simp [rhs,h.ne_empty]


/-- Sum over legal partitions, dropping zero terms. -/
private theorem restrict {J : Type*} [Fintype J] (p : J → Prop) (f : J → ℝ)
    (h : ∀ i, ¬p i → f i = 0) :
    ∑ i, f i = ∑ i : Subtype p, f i.val := by
  rw [← Fintype.sum_subtype_add_sum_subtype p]
  have hh : ∑ i : {i // ¬p i}, f i.val = 0 := sum_eq_zero fun i _ => h i.val i.property
  rw [hh, add_zero]

theorem accepts_feasible {x : Column V I → ℝ} (h : Accepts x) : Feasible (tupleMass x) := by
  obtain ⟨hx,hr,hn,hb⟩ := (equations x).mp h
  refine ⟨fun e => hx (.inl e), hr, ?_⟩
  intro y
  let π (P : Part V) : ℝ := if hp : Split P then blockMass x y ⟨P,hp⟩ else 0
  have hz (P : Part V) (h : ¬Split P) : π P = 0 := by simp [π,h]
  have hv (Q : Legal V) : π Q.val = blockMass x y Q := by simp [π,Q.property]
  refine ⟨π, ?_, ?_, ?_, ?_⟩
  · intro P
    unfold π
    split
    · exact hx _
    · exact le_rfl
  · rw [restrict Split π hz]
    simpa only [hv] using hn y
  · intro P hp
    by_contra hf
    exact hp (hz P hf)
  · intro B he
    rw [restrict Split (fun P => if B ∈ P then π P else 0)
      (fun P h => by simp [hz P h]), hb _ _ he]
    simp only [hv]

theorem lift_feasible {z : Tuple V I → ℝ} (h : Feasible z) :
    ∃ x, Accepts x ∧ tupleMass x = z := by
  choose π hp using h.mixtures
  let x : Column V I → ℝ := Sum.elim z (fun yQ => π yQ.1 yQ.2.val)
  have zero (y : Tuple V I) (P : Part V) (h : ¬Split P) : π y P = 0 := by
    by_contra h'
    exact h ((hp y).valid P h')
  refine ⟨x, (equations x).mpr ⟨?_,h.rows,?_,?_⟩, rfl⟩
  · rintro (e|⟨y,P⟩)
    · exact h.nonneg e
    · exact (hp y).nonneg P.val
  · intro y
    have he := (hp y).total
    rw [restrict Split _ (zero y)] at he
    exact he
  · intro y B he
    have hv := (hp y).blocks B he
    rw [restrict Split (fun P => if B ∈ P then π y P else 0)
      (fun P h => by simp [zero y P h])] at hv
    exact hv

/-- Equality of the projected polytope and the feasible set of the theorem. -/
theorem equivalent (z : Tuple V I → ℝ) : Feasible z ↔ ∃ x, Accepts x ∧ tupleMass x = z := by
  refine ⟨lift_feasible, ?_⟩
  rintro ⟨x,h,rfl⟩
  exact accepts_feasible h


def objective (w : Tuple V I → ℤ) : Column V I → ℤ := Sum.elim w (fun _ => 0)

def total (w : Tuple V I → ℤ) (x : Column V I → ℝ) : ℝ :=
  ∑ j, x j * (objective w j:ℝ)

omit [DecidableEq I] in
theorem total_eq (w : Tuple V I → ℤ) (x : Column V I → ℝ) :
    total w x = value (fun e => (w e:ℝ)) (tupleMass x) := by
  simp [total,Fintype.sum_sum_type,objective,value,tupleMass]

def Optimal (w : Tuple V I → ℤ) (x : Column V I → ℝ) : Prop :=
  Accepts x ∧ ∀ x', Accepts x' → total w x' ≤ total w x

/-- The hidden alignment enters only the test for success. Any optimizer
has the same tuple masses. No condition is placed on how ties are broken. -/
def Solves (a : V) (σ : Orders V I) (w : Tuple V I → ℤ) : Prop :=
  (∃ x, Optimal w x) ∧ ∀ x, Optimal w x → tupleMass x = plan σ (truth a)

theorem solves_of_wins {a : V} {σ : Orders V I} {w : Tuple V I → ℤ}
    (h : WinsFor a σ (fun e => (w e:ℝ))) : Solves a σ w := by
  obtain ⟨x,hx,hx'⟩ := lift_feasible h.1
  have hr (y : Column V I → ℝ) (hy : Accepts y) (hne : tupleMass y ≠ plan σ (truth a)) :
      total w y < total w x := by
    rw [total_eq,total_eq,hx']
    exact h.2 _ (accepts_feasible hy) hne
  constructor
  · refine ⟨x,hx,fun y hy => ?_⟩
    by_cases he : tupleMass y = plan σ (truth a)
    · rw [total_eq,total_eq,hx',he]
    · exact (hr y hy he).le
  · intro y hy
    by_contra hne
    exact not_le_of_gt (hr y hy.1 hne) (hy.2 x hx)

end
end MultiView.Many.Program
