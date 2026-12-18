module
public import Sockets.Placement

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {A : Finset I}

def lottery (h : A.Nonempty) : Dist I := by
  refine ⟨fun i => if i ∈ A then (A.card:ℝ)⁻¹ else 0,fun _ => by dsimp only;split <;> positivity,?_⟩
  have ha := card_pos.mpr h
  simp [mul_inv_cancel₀ (show (A.card:ℝ) ≠ 0 by positivity)]

theorem lottery_at (h : A.Nonempty) (x : I) :
    lottery h x = if x ∈ A then (A.card:ℝ)⁻¹ else 0 := rfl

theorem lottery_E (h : A.Nonempty) (f : I → ℝ) :
    (lottery h).E f = (∑ i ∈ A, f i) / A.card := by
  simp [Dist.E,lottery_at,ite_mul,div_eq_inv_mul,mul_sum]

theorem lottery_bound (h : A.Nonempty) (x : I) : lottery h x ≤ (A.card:ℝ)⁻¹ := by
  rw [lottery_at]
  split <;> first | exact le_rfl | positivity

theorem lottery_in (h : A.Nonempty) {x : I} (hx : lottery h x ≠ 0) : x ∈ A := by
  by_contra ht
  exact hx (ite_eq_right ht)

theorem lottery_same {B : Finset I} (h : A.Nonempty) (k : B.Nonempty)
    (e : A = B) : lottery h = lottery k := by subst B;rfl

theorem lottery_full [Nonempty I] : lottery (univ_nonempty (α := I)) = Dist.uniform I := by
  exact Dist.ext_E fun f => by rw [lottery_E,Dist.uniform_E,card_univ]

variable {Y : Type} {n k m d : ℕ} {tag : Fin k → Y}
  {i j : Fin k} {r : Fin n} {a b C : ℝ}

abbrev Wire (n k : ℕ) := Fin n × Fin k
def kind (n : ℕ) (tag : Fin k → Y) (x : Wire n k) : Y := tag x.2
abbrev Design (n : ℕ) (tag : Fin k → Y) := Deck (kind n tag)
abbrev wireLaw (n : ℕ) (tag : Fin k → Y) := shuffle (kind n tag)

theorem wire_tag (e : Design n tag) (z : Wire n k) :
    tag (e.val z).2 = tag z.2 := keeps e z

variable [DecidableEq Y]

def lane (tag : Fin k → Y) (i : Fin k) := univ.filter (fun j => tag j = tag i)
theorem lane_mem : j ∈ lane tag i ↔ tag j = tag i := by simp [lane]
theorem lane_nonempty (tag : Fin k → Y) (i : Fin k) : (lane tag i).Nonempty :=
  ⟨i,lane_mem.mpr rfl⟩

def routes (tag : Fin k → Y) (i : Fin k) := lottery (lane_nonempty tag i)

theorem routes_at (tag : Fin k → Y) (i j : Fin k) :
    routes tag i j = if tag j = tag i then ((lane tag i).card:ℝ)⁻¹ else 0 := by
  simp only [routes,lottery_at,lane_mem]

theorem routes_support (h : routes tag i j ≠ 0) : tag j = tag i :=
  lane_mem.mp (lottery_in _ h)

theorem routes_equal (he : tag i = tag j) : routes tag i = routes tag j := by
  apply lottery_same
  ext l
  simp [lane_mem,he]

theorem routes_sym (tag : Fin k → Y) : Symmetric (routes tag) := by
  intro i j
  by_cases h : tag i = tag j
  · rw [routes_equal h,routes_at,routes_at,ite_eq_left h,ite_eq_left rfl]
  rw [routes_at,routes_at,ite_eq_right (Ne.symm h),ite_eq_right h]

/-- Independently select a free row and a slot in the requested class. -/
def target (tag : Fin k → Y) {A : Finset (Fin n)} (h : A.Nonempty)
    (i : Fin k) := (lottery h).prod (routes tag i)

variable {D : Finset (Fin n)} {x : Wire n k}

theorem target_bound (tag : Fin k → Y) (h : D.Nonempty) (i : Fin k) (x : Wire n k) :
    target tag h i x ≤ (D.card:ℝ)⁻¹ :=
  (mul_le_of_le_one_right ((lottery h).nn x.1) ((routes tag i).le x.2)).trans (lottery_bound h _)

theorem target_in (h : D.Nonempty) (he : target tag h i x ≠ 0) :
    x.1 ∈ D ∧ tag x.2 = tag i :=
  ⟨lottery_in _ (left_ne_zero_of_mul he),routes_support (right_ne_zero_of_mul he)⟩

theorem target_E (tag : Fin k → Y) (h : D.Nonempty) (i : Fin k) (f : Wire n k → ℝ) :
    (target tag h i).E f = (lottery h).E fun r => (routes tag i).E fun j => f (r,j) :=
  Dist.prod_E _ _ _

theorem free_draw (h : D.Nonempty) {s : I → Wire n k} (hs : Function.Injective s)
    (hd : ∀ i, (s i).1 ∈ D) (hc : 0 ≤ C)
    (G : Design n tag → (I → Wire n k) → ℝ) (hG : ∀ e v, |G e v| ≤ C)
    (hm : ∀ e σ : Design n tag, (∀ x, x.1 ∉ D → σ.val x = x) → ∀ v, G (e*σ) v = G e v) :
    |(wireLaw n tag).E (fun e => G e (e.val ∘ s)) -
      (wireLaw n tag).E (fun e => (joint (fun i => target tag h (s i).2)).E
        (fun w => G e (e.val ∘ w)))| ≤
      2*C * (Fintype.card I * (Fintype.card I*(D.card:ℝ)⁻¹)) :=
  independent_positions hs hd (fun _ _ he => target_in h he) (by positivity)
    (fun _ => target_bound _ _ _) hc G hG hm
end
end Sockets

