module
public import OddSpin.ColoredBound
public import OddSpin.Compress

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Even-moment coordinates of finite conditional experiments -/

open Set Moment
variable {X : Type} {ms : List ℝ} {D : X → ℝ} {n i : ℕ}
  {T : Shape} {x y : Box forest} {r s a : ℝ}

def duo (t : ℝ) : Shape := fun i j => if i < 2 ∧ j < 2 then
    if i=j then 1 else t
  else 0

@[fun_prop] lemma duo_meas : Measurable duo := by
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  unfold duo; split_ifs <;> fun_prop

lemma duo_at (h : Valid 2 T) : duo (T 0 1) = T := by
  funext i j
  by_cases hi : i<2
  · by_cases hj : j<2
    · rw [duo,ite_eq_left ⟨hi,hj⟩]
      split
      · subst j; exact (h.refl hi).symm
      interval_cases i <;> interval_cases j <;> first | rfl | contradiction | exact h.comm _ _
    simp [duo,hj,h.comm i j,h.upper (not_lt.mp hj)]
  simp [duo,hi,h.upper (not_lt.mp hi)]

lemma duo_valid {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : Valid 2 (duo t) := by
  have h₀ : Valid 1 (add 0 0 0 0) := first_good.toValid
  have h := h₀.add_valid 0 ht
  have he : add (add 0 0 0 0) 1 0 t 0 1 = t := by
    rw [add_rev (by decide : (0:ℕ) ≠ 1),h₀.refl zero_lt_one]
    simp [born,max_eq_right ht.1,min_eq_right ht.2]
  have hh := duo_at h
  rw [he] at hh
  rwa [hh]

def pack (f : ℕ → Shape → ℝ) : Box forest
  | 0 => fun t => f 2 (duo t)
  | i+1 => f (degree (i+1))

def coords (x : Tower X ms) (σ : X → ℝ) : Box forest := pack (moment x σ)

lemma coord_raw (u : Tower X ms) (v : X → ℝ) (i : ℕ) (h : Valid (degree i) T) :
    Tree.raw (coords u v) (degree i) T = moment u v (degree i) T := by
  rw [raw_at]
  cases i with
  | zero =>
    change moment u v 2 (duo (T 0 1)) = _
    rw [duo_at h]; rfl
  | succ => rfl

lemma coords_cube (u : Tower X ms) (hh : ∀ a, |D a| ≤ 1) : Cube (coords u D) where
  meas i := by
    cases i with
    | zero => exact (moment_reads u D 2).meas.comp duo_meas
    | succ i => exact (moment_reads u D (degree (i+1))).meas
  bd i := by
    cases i with
    | zero => exact fun t => moment_bd u hh 2 (duo t)
    | succ i => exact moment_bd u hh (degree (i+1))

lemma raw_sub (x y : Box forest) (n : ℕ) (T : Shape) :
    Tree.raw (x-y) n T = Tree.raw x n T - Tree.raw y n T := rfl

lemma raw_test (hx : Bdd x r) (n : ℕ) : Test (Tree.raw x n) :=
  ⟨(hx.meas _).comp (view_law _).measurable,r,fun _ => hx.bd _ _⟩

lemma raw_slot (hx : Bdd x r) (hy : Bdd y s) (i : ℕ) :
    slotProd x y i = pairU (degree i) (Tree.raw x (degree i)) (Tree.raw y (degree i)) := by
  rw [raw_at,raw_at,slotProd,pairU]
  have h := view_law i
  rw [← h.map_eq,integral_map h.measurable.aemeasurable (show Measurable (fun t => x i t*y i t) from (hx.meas i).mul (hy.meas i)).aestronglyMeasurable]

lemma raw_rms (hx : Bdd x r) (i : ℕ) :
    (rms (law (degree i)) (Tree.raw x (degree i)))^2 = slotSq x i := by
  rw [rms_sq,raw_at,slotSq]
  have h := view_law i
  rw [← h.map_eq,integral_map h.measurable.aemeasurable ((hx.meas i).pow_const 2).aestronglyMeasurable]

lemma rms_slot_le (ha : a ∈ Ioo (0:ℝ) 1) (hx : Bdd x r) (i : ℕ) :
    a^i * rms (law (degree i)) (Tree.raw x (degree i)) ≤ 2^i*size a x := by
  have h := slot_le ha hx i
  rw [Moment.weight,div_mul_eq_mul_div,div_le_iff₀ (by positivity),← size_sq] at h
  have hp : (i:ℝ)+1 ≤ ((2:ℝ)^i)^2 := by
    have hb : (i:ℝ)+1 ≤ 2^i := by exact_mod_cast Nat.lt_two_pow_self (n:=i)
    nlinarith [show (1:ℝ) ≤ 2^i by exact one_le_pow₀ (by norm_num)]
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
  rw [mul_pow,mul_pow,raw_rms hx,← pow_mul,mul_comm i,pow_mul]
  exact h.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hp (sq_nonneg _))


end
end OddSpin.Layer
