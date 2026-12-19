module
public import OddSpin.Relabel

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
namespace OddSpin.Tree
noncomputable section
open Replica

/-! # Swapping the last two coordinates -/

variable {n i j l : ℕ} {T V A : Shape}
open Equiv

def targets (A : Shape) (i : ℕ) : Levels := fun j => max (A i j) (A j i)

lemma Boxed.target (h : Boxed n A) (hi : i < n) (hj : j < n) :
    targets A i j ∈ Icc (0:ℝ) 1 :=
  ⟨(h _ hi _ hj).1.trans (le_max_left _ _),max_le (h _ hi _ hj).2 (h _ hj _ hi).2⟩

lemma above_two (hA : Boxed (n+2) A) (hv : Valid (n+2) V) (h : Agrees n T V) :
    yes (above (n+2) A V) = yes (above n A T) *
      joint n (targets A n) (targets A (n+1)) (targets A (n+1) n) V := by
  have hl : hit (n+1) (targets A (n+1)) V (n+1) ↔
      hit n (targets A (n+1)) V (n+1) ∧ targets A (n+1) n ≤ V n (n+1) := by
    rw [hv.comm n (n+1)]
    constructor
    · intro ht; exact ⟨fun i hi => ht i (by omega),ht _ (by omega)⟩
    · rintro ⟨ht,hh⟩ i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
      · exact hh
      exact ht _ hi
  rw [above_succ hv (by omega) (hA (n+1) (by omega) (n+1) (by omega)).2,
    above_succ hv (by omega) (hA n (by omega) n (by omega)).2,← above_congr h]
  change yes ((above n A T ∧ hit n (targets A n) V n) ∧
    hit (n+1) (targets A (n+1)) V (n+1)) = _
  rw [hl,and_assoc,yes_and,joint]

def Within (n : ℕ) (σ : Equiv.Perm ℕ) := ∀ i, σ i < n ↔ i < n

lemma Within.fn {σ : Equiv.Perm ℕ} (h : Within n σ) : ∀ i < n, σ i < n :=
  fun _ hi => (h _).mpr hi

lemma within_swap (hi : i < n) (hj : j < n) : Within n (swap i j) := by
  intro k
  by_cases h : k=i
  · simp [h,hi,hj]
  by_cases h' : k=j
  · simp [h',hi,hj]
  rw [swap_apply_of_ne_of_ne h h']

def sw (n : ℕ) := pick (n+2) (swap n (n+1))

lemma sw_eq (hi : i < n) : swap n (n+1) i = i :=
  swap_apply_of_ne_of_ne hi.ne (by omega)

lemma sw_agrees (n : ℕ) (V : Shape) : Agrees n V (sw n V) := by
  intro i hi j hj
  rw [sw,pick_at (by omega : i < n+2) (by omega : j < n+2),sw_eq hi,sw_eq hj]

lemma hit_sw (n : ℕ) (A : Levels) (V : Shape) (hi : i < n+2) :
    hit n A (sw n V) i ↔ hit n A V (swap n (n+1) i) := by
  unfold hit
  exact forall_congr' fun j => forall_congr' fun hj => by
    rw [sw,pick_at hi (by omega : j < n+2),sw_eq hj]

lemma joint_sw (n : ℕ) (A B : Levels) (s : ℝ) (h : Valid (n+2) V) :
    joint n A B s (sw n V) = joint n B A s V := by
  rw [joint,joint,hit_sw _ _ _ (by omega),hit_sw _ _ _ (by omega),sw,
    pick_at (by omega : n<n+2) (by omega : n+1<n+2),swap_apply_left,swap_apply_right,
    h.comm (n+1) n,and_left_comm]

lemma sw_valid (h : Valid (n+2) V) : Valid (n+2) (sw n V) :=
  h.pick_valid (within_swap (by omega : n < n+2) (by omega : n+1 < n+2)).fn

theorem last_swap (n : ℕ) : Correct (n+2) (n+2) (swap n (n+1)) := by
  have hw : Within (n+2) (swap n (n+1)) := within_swap (by omega) (by omega)
  by_cases hn : n=0
  · subst n
    have he : sw 0 =ᵐ[law 2] id := by
      filter_upwards [valid_ae 2] with V hv
      apply (sw_valid (n:=0) hv).agrees_eq hv
      intro i hi j hj
      change i < 2 at hi; change j < 2 at hj
      rw [sw,pick_at hi hj]
      interval_cases i <;> interval_cases j <;>
        simp [hv.diag,hv.comm 1 0]
    exact ⟨pick_meas _ _,(Measure.map_congr he).trans Measure.map_id⟩
  have hpos := Nat.pos_of_ne_zero hn
  apply correct_of_above hw.fn
  intro A ha
  have hh : Measurable (fun U => yes (above (n+2) A (sw n U))) :=
    (above_meas _ _).comp (pick_meas _ _)
  change (∫ V, yes (above (n+2) A (sw n V)) ∂law (n+2)) = _
  rw [twice_integral hpos hh (fun _ => yes_bd _),
    twice_integral hpos (above_meas _ _) (fun _ => yes_bd _)]
  congr 2
  apply integral_congr_ae
  filter_upwards [valid_ae n] with T ht
  have hx := exchange_two hpos ht
    (A:=targets A (n+1)) (B:=targets A n)
    (fun i hi => ha.target (by omega) (by omega))
    (fun i hi => ha.target (by omega) (by omega)) (targets A (n+1) n)
  have hL := twice_congr ht (fun U hu hg => (above_two ha (sw_valid hu)
    (hg.trans (sw_agrees _ _))).trans (congrArg (_*·) (joint_sw _ _ _ _ hu)))
  have hR := twice_congr ht (fun U hu hg => above_two ha hu hg)
  rw [hL,hR,twice_left,twice_left,hx]

end
end OddSpin.Tree
