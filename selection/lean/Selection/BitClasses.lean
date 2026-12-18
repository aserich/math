module
public import Selection.BitAgreement

/-! The class-normalized score of Mossel, Sly and Sohn and its conversion to
the vertex fraction. Empty classes contribute zero. -/
@[expose] public section
open Selection Real Finset Filter Topology
noncomputable section
namespace Sparse.SBM
variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ}

def classSize (x : Config Q n) (a : Q) := ∑ i, hits (x i) a
def within (x y : Config Q n) (e : Equiv.Perm Q) (a : Q) :=
  (∑ i, hits (x i) a * hits (e a) (y i)) / classSize x a

def normalized (x y : Config Q n) :=
  univ.sup' univ_nonempty (fun e => (∑ a, within x y e a) / Fintype.card Q)

def variation (x : Config Q n) :=
  ∑ a, |classSize x a / (n:ℝ) - 1 / Fintype.card Q|

omit [Fintype Q] in
theorem hit_range (a b : Q) : hits a b ∈ Set.Icc (0:ℝ) 1 := by
  unfold hits
  split <;> simp

omit [Fintype Q] in
theorem in_class (x y : Config Q n) (e : Equiv.Perm Q) (a : Q) :
    within x y e a ∈ Set.Icc (0:ℝ) 1 ∧ classSize x a * within x y e a =
      ∑ i, hits (x i) a * hits (e a) (y i) := by
  let v := ∑ i, hits (x i) a * hits (e a) (y i)
  have hv : 0 ≤ v := sum_nonneg fun _ _ => mul_nonneg (hit_range _ _).1 (hit_range _ _).1
  have hc : v ≤ classSize x a := sum_le_sum fun _ _ =>
    mul_le_of_le_one_right (hit_range _ _).1 (hit_range _ _).2
  change v / classSize x a ∈ _ ∧ classSize x a * (v / classSize x a) = v
  rcases (hv.trans hc).eq_or_lt with h|h
  · have hz : v = 0 := le_antisymm (hc.trans_eq h.symm) hv
    simp [hz]
  exact ⟨⟨div_nonneg hv h.le,(div_le_iff₀ h).mpr (by simpa)⟩,mul_div_cancel₀ _ h.ne'⟩

theorem normalized_le (x y : Config Q n) : normalized x y ≤ 1 := by
  refine (sup'_le_iff _ _).mpr ?_
  intro e _
  refine (div_le_div_of_nonneg_right (sum_le_sum (s:=univ) (fun a _ =>
    (in_class x y e a).1.2)) (Nat.cast_nonneg (α:=ℝ) (Fintype.card Q))).trans ?_
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one]
  exact div_self_le_one _

theorem class_comparison (x y : Config Q n) : agreement x y ≤ normalized x y + variation x := by
  refine (sup'_le_iff _ _).mpr ?_
  intro e _
  have he : score x y e = ∑ a, classSize x a / (n:ℝ) * within x y e a := by
    calc
      _ = (∑ i, ∑ a, hits (x i) a * hits (e a) (y i)) / n := by
        unfold score
        congr 1
        exact sum_congr rfl fun i _ => by
          rw [sum_eq_single_of_mem (x i) (mem_univ _)]
          · simp [hits]
          intro b _ hb
          simp [hits,Ne.symm hb]
      _ = _ := by
        rw [sum_comm,sum_div]
        refine sum_congr rfl fun a _ => ?_
        rw [← (in_class x y e a).2,div_mul_eq_mul_div]
  rw [he]
  refine le_trans ?_ (add_le_add (le_sup' (fun u => (∑ a, within x y u a) / Fintype.card Q)
    (mem_univ e)) le_rfl)
  unfold variation
  rw [sum_div,← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  have hw := (in_class x y e a).1
  have hv := mul_le_of_le_one_right
    (abs_nonneg (classSize x a / (n:ℝ) - 1 / Fintype.card Q)) hw.2
  have hu := mul_le_mul_of_nonneg_right (le_abs_self (classSize x a / (n:ℝ) - 1 / Fintype.card Q)) hw.1
  simp only [div_eq_mul_inv] at *
  linarith

variable [Nonempty Q]

def labels (Q : Type) [Fintype Q] [Nonempty Q] (n : ℕ) := iid (Dist.uniform Q) n

theorem fraction_deviation (z : Config Q n) (hn : 0 < (n:ℝ)) :
    (labels Q n).E (fun x => |(∑ i, hits (x i) (z i)) / n - 1 / Fintype.card Q|) ≤
      √(1/(n:ℝ)) := by
  let f := fun x : Config Q n => ∑ i, hits (x i) (z i)
  let p := labels Q n
  let u := 1 / (Fintype.card Q:ℝ)
  have avg (i : Fin n) : p.E (fun x => hits (x i) (z i)) = u := by
    rw [show p = joint (fun _ : Fin n => Dist.uniform Q) from rfl,
      marginal (fun _ => Dist.uniform Q) i (fun x => hits x (z i))]
    simp [Dist.uniform_E,hits,u]
  have mu : p.E f = n*u := by
    unfold f
    rw [p.sum univ (fun x i => hits (x i) (z i))]
    simp [avg]
  have sens (x i b) : |f x - f (Function.update x i b)| ≤ 1 := by
    unfold f
    rw [← sum_sub_distrib,sum_eq_single_of_mem i (mem_univ _)]
    · have h1 := hit_range (x i) (z i)
      have h2 := hit_range (Function.update x i b i) (z i)
      exact abs_sub_le_iff.mpr ⟨by linarith [h1.2,h2.1],by linarith [h1.1,h2.2]⟩
    intro j _ hj
    rw [Function.update_of_ne hj,sub_self]
  have hv : p.E (fun x => f x ^ 2) ≤ (p.E f)^2 + n*1^2 := iid_variance _ sens
  have h := p.jensen_sq (fun x => |f x / n - u|)
  refine le_trans (le_abs_self _) (abs_le_of_sq_le_sq (h.trans ?_) (by positivity))
  rw [Real.sq_sqrt (by positivity)]
  simp only [sq_abs]
  rw [p.square,p.div,mu]
  simp only [div_pow,p.div]
  rw [mu] at hv
  field_simp
  nlinarith


theorem prior_average (hn : 0 < (n:ℝ)) :
    (labels Q n).E variation ≤ Fintype.card Q * √(1/(n:ℝ)) := by
  unfold variation
  rw [Dist.sum (labels Q n) univ
    (fun x a => |classSize x a / (n:ℝ) - 1 / Fintype.card Q|)]
  refine (sum_le_sum (s:=univ) (fun a _ => fraction_deviation (fun _ => a) hn)).trans_eq ?_
  simp

theorem independent_score (hn : 0 < (n:ℝ)) (y : Config Q n) :
    (labels Q n).E (fun x => agreement x y) ≤
      1 / Fintype.card Q + Fintype.card (Equiv.Perm Q) * √(1/(n:ℝ)) := by
  let u := 1 / (Fintype.card Q:ℝ)
  let V := fun x e => |score x y e - u|
  have h (x) : agreement x y ≤ u + ∑ e, V x e := by
    refine (sup'_le_iff _ _).mpr ?_
    intro e _
    have hb := (le_abs_self (score x y e-u)).trans (single_le_sum (f:=V x)
      (fun _ _ => abs_nonneg _) (mem_univ e))
    linarith
  have he (e) : (labels Q n).E (fun x => V x e) ≤ √(1/(n:ℝ)) := by
    simpa only [V,score,hits,Equiv.eq_symm_apply,u] using
      fraction_deviation (fun i => e.symm (y i)) hn
  refine ((labels Q n).mono h).trans ?_
  rw [Dist.add,Dist.const,Dist.sum _ univ V]
  exact add_le_add le_rfl ((sum_le_sum (fun e _ => he e)).trans_eq (by simp))

variable {Y : Type} [Fintype Y]

def expected (K : Config Q n → Selection.Dist Y) (T : Y → Config Q n) :=
  (labels Q n).E fun x => (K x).E fun y => agreement x (T y)

def classExpected (K : Config Q n → Selection.Dist Y) (T : Y → Config Q n) :=
  (labels Q n).E fun x => (K x).E fun y => normalized x (T y)

theorem expected_bound (K : Config Q n → Selection.Dist Y) (T : Y → Config Q n)
    (hn : 0 < (n:ℝ)) :
    expected K T ≤ classExpected K T + Fintype.card Q * √(1/(n:ℝ)) := by
  have h (x) := (K x).mono fun y => class_comparison x (T y)
  simp only [Dist.add, Dist.const] at h
  refine ((labels Q n).mono h).trans ?_
  rw [Dist.add]
  exact add_le_add le_rfl (prior_average hn)

theorem classExpected_le (K : Config Q n → Selection.Dist Y) (T : Y → Config Q n) :
    classExpected K T ≤ 1 :=
  ((labels Q n).mono (g := fun _ => 1) fun x =>
    ((K x).mono fun y => normalized_le x (T y)).trans_eq ((K x).const _)).trans_eq (Dist.const _ _)

theorem noise_bound (D : Selection.Dist Y) (T : Y → Config Q n)
    (hn : 0 < (n:ℝ)) :
    expected (fun _ => D) T ≤ 1 / Fintype.card Q + Fintype.card (Equiv.Perm Q) * √(1/(n:ℝ)) := by
  unfold expected
  rw [Dist.swap]
  exact (D.mono (fun y => independent_score hn (T y))).trans_eq (Dist.const _ _)

theorem sampling_error (a : ℝ) : Tendsto (fun n : ℕ => a * √(1/(n:ℝ))) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa using h.sqrt.const_mul a

