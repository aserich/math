module

public import OddSpin.Twist
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

namespace OddSpin.Contact

noncomputable section

/-!
Finite algebra used at a pressure maximum. All signs are retained.
The list version accommodates distinct species at each occurrence.
-/

theorem secant {R : Type*} [CommRing R] (p : ℕ) (x q : R) :
    (∑ j ∈ Finset.range p, x^j * q^(p-1-j)) * (x-q) = x^p - q^p :=
  geom_sum₂_mul x q p

theorem admissible {R : Type*} [CommMonoid R] {D : Set R}
    (unit : 1 ∈ D) (close : ∀ x ∈ D, ∀ y ∈ D, x*y ∈ D)
    {x q : R} (hx : x ∈ D) (hq : q ∈ D) (p j : ℕ) : x^j * q^(p-1-j) ∈ D := by
  have hp {v : R} (hv : v ∈ D) (k : ℕ) : v^k ∈ D := by
    induction k with
    | zero => simpa
    | succ k ih => rw [pow_succ]; exact close _ ih _ hv
  exact close _ (hp hx _) _ (hp hq _)

/-- The contact value can only be maximal at zero physical intensity
    when the overlap comparison error is smaller than the penalty. -/
theorem boundary {t E X Q V η : ℝ} (ht : 0 ≤ t) (hη : |E-X| < η)
    (hid : X-Q = V) (hcontact : 0 < t → E-V-Q+η ≤ 0) : t = 0 := by
  by_contra hn
  linarith [(abs_lt.mp hη).1,hcontact (lt_of_le_of_ne ht (Ne.symm hn))]

/-- The two-sided estimate using the same parameters for the low
    cavity increment and the concentration hypothesis. -/
theorem low_increment {A A' P P' s s' B v ε : ℝ}
    (he : A = P-s*B) (ht : P'-s'*B ≤ A') (h : A'-A ≤ v+ε) :
    P'-P ≤ v+ε+(s'-s)*B := by linarith

theorem response_norm {a b c ε : ℝ} (hx : |a-c| ≤ ε) (hy : |c-b| ≤ ε) :
    a + b - 2*c ≤ 2*ε := by linarith [abs_le.mp hx,abs_le.mp hy]

theorem contraction {Δ U ρ ε : ℝ} (hρ : 0 ≤ ρ) (hs : ρ+ε < 1)
    (hu : U^2 ≤ Δ^2) (h : Δ^2 ≤ ρ*U^2+ε*Δ^2) : Δ = 0 := by
  by_contra hn
  linarith [mul_le_mul_of_nonneg_left hu hρ, mul_lt_mul_of_pos_right hs (sq_pos_of_ne_zero hn)]

section Product

variable {R : Type*} [CommRing R]

/-- For each occurrence we insert the product of the preceding q's
    and following x's. The prefix product is fixed during the differentiation. -/
def messages (pre : R) : List (R × R) → List ((R × R) × R)
  | [] => []
  | v::tail => (v, pre * (tail.map Prod.fst).prod) :: messages (pre*v.2) tail

theorem arity (pre : R) (l : List (R × R)) : (messages pre l).length = l.length := by
  induction l generalizing pre with
  | nil => rfl
  | cons _ l ih => simp [messages, ih]

theorem product_secant (pre : R) (l : List (R × R)) :
    ((messages pre l).map (fun v => (v.1.1-v.1.2)*v.2)).sum =
    pre*((l.map Prod.fst).prod - (l.map Prod.snd).prod) := by
  induction l generalizing pre with
  | nil => simp [messages]
  | cons v l ih =>
    simp only [messages,List.map_cons,List.sum_cons,List.prod_cons,ih]
    ring

theorem product_feasible {D : Set R} (unit : 1 ∈ D)
    (close : ∀ x ∈ D, ∀ y ∈ D, x*y ∈ D)
    {pre : R} (hp : pre ∈ D) (l : List (R × R))
    (hl : ∀ v ∈ l, v.1 ∈ D ∧ v.2 ∈ D) : ∀ u ∈ messages pre l, u.2 ∈ D := by
  have hprod (a : List (R × R)) (h : ∀ v ∈ a, v.1 ∈ D ∧ v.2 ∈ D) :
      (a.map Prod.fst).prod ∈ D := by
    induction a with
    | nil => simpa
    | cons v a ih =>
      rw [List.map_cons,List.prod_cons]
      exact close _ (h v (by simp)).1 _ (ih (fun u hu => h _ (List.mem_cons_of_mem _ hu)))
  induction l generalizing pre with
  | nil => simp [messages]
  | cons v l ih =>
    have ht : ∀ u ∈ l, u.1 ∈ D ∧ u.2 ∈ D := fun u hu => hl _ (List.mem_cons_of_mem _ hu)
    intro u hu
    rw [messages,List.mem_cons] at hu
    rcases hu with h | h
    · rw [h]
      exact close _ hp _ (hprod l ht)
    · exact ih (close _ hp _ (hl _ (by simp)).2) ht _ h

end Product
end
end OddSpin.Contact
