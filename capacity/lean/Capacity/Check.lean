module

public import Capacity.Affinity

/-! A parity factor with a reported syndrome. The distinguished input
is omitted. All the other inputs are fair and observed independently. -/
@[expose] public section
namespace Capacity
open Real Finset
noncomputable section

theorem bit_twice (a : B₂) : a+a = 0 := (by decide : ∀ a : Fin 2, a+a=0) a

theorem fair_shift (a : B₂) (f : B₂ → ℝ) :
    fair.E (fun b ↦ f (b+a)) = fair.E f := by
  exact (FD.map_E fair (Equiv.addRight a) f).symm.trans
    (congrArg (fun r ↦ r.E f) (FD.unif_map_equiv (Equiv.addRight a)))

theorem spin_sum {I : Type} (s : Finset I) (f : I → B₂) :
    spins (∑ i ∈ s, f i) = ∏ i ∈ s, spins (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha,prod_insert ha,spin_add,ih]

namespace Ch
variable {I : Type} [Fintype I] [DecidableEq I] (x : I → BC)
abbrev Data (x : I → BC) := (i : I) → (x i).Y
abbrev feeds := FD.pi fun i ↦ (x i).observed
abbrev givenData (y : Data x) := FD.pi fun i ↦ (x i).posterior (y i)
abbrev inputData (a : I → B₂) := FD.pi fun i ↦ (x i).law (a i)
abbrev truth (I : Type) [Fintype I] [DecidableEq I] := FD.pi fun _ : I ↦ fair
abbrev par (a : I → B₂) : B₂ := ∑ i,a i
abbrev parts (y : Data x) := (givenData x y).map par

theorem data_bayes (a : I → B₂) (y : Data x) :
    feeds x y * givenData x y a = truth I a * inputData x a y := by
  simp only [feeds,givenData,truth,inputData,FD.pi_apply,← prod_mul_distrib]
  exact Fintype.prod_congr _ _ fun i ↦ FD.bayes fair (x i).law (y i) (a i)

theorem data_swap (f : (I → B₂) → Data x → ℝ) :
    (truth I).E (fun a ↦ (inputData x a).E (f a)) =
      (feeds x).E (fun y ↦ (givenData x y).E (fun a ↦ f a y)) := by
  simp only [FD.E,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Fintype.sum_congr _ _ fun y ↦ Fintype.sum_congr _ _ fun a ↦ by
    rw [← mul_assoc,← mul_assoc,data_bayes]

theorem par_mag (y : Data x) :
    ((parts x y).magnetic : ℝ) = ∏ i, ((x i).bias (y i):ℝ) := by
  rw [FD.mag_spin,parts,FD.map_E]
  simp only [par,spin_sum,bias,FD.mag_spin]
  exact FD.pi_E_prod _ fun _ ↦ spins

/-- This experiment is exactly the likelihood message to the omitted socket. -/
abbrev check : BC :=
  ⟨Data x × B₂,fun b ↦ (truth I).bind fun a ↦
    (inputData x a).map fun y ↦ (y,b+par a)⟩

theorem check_E (b : B₂) (f : Data x × B₂ → ℝ) :
    ((check x).law b).E f = (truth I).E fun a ↦
      (inputData x a).E fun y ↦ f (y,b+par a) := by
  unfold check
  simp only [FD.bind_E, FD.map_E]

theorem check_mono {x x' : I → BC} (h : ∀ i, x i ≤ x' i) : check x ≤ check x' := by
  have ht : ∀ i, ∃ k : (x' i).Y → FD (x i).Y,
      ∀ a,(x i).law a = ((x' i).law a).bind k := h
  choose k hk using ht
  apply refines (x:=check x) (y:=check x')
    (fun z ↦ (FD.pi fun i ↦ k i (z.1 i)).map fun y ↦ (y,z.2))
  intro b f
  rw [check_E,check_E]
  apply FD.agree
  intro a
  have he : inputData x a = (inputData x' a).bind (fun z ↦ FD.pi fun i ↦ k i (z i)) :=
    (congrArg FD.pi (funext fun i ↦ hk i (a i))).trans
      (FD.pi_bind (fun i ↦ (x' i).law (a i)) k).symm
  rw [he,FD.bind_E]
  exact FD.agree _ fun y ↦ (FD.map_E _ _ _).symm

theorem check_law (b : B₂) :
    (check x).law b =
      (feeds x).join fun y ↦ (parts x y).map (fun c ↦ b+c) := by
  apply FD.ext_E
  intro f
  rw [check_E, data_swap x (fun a y ↦ f (y,b+par a)),FD.join_E]
  exact FD.agree _ fun y ↦ by simp only [parts,FD.map_E]

theorem check_mass (b : B₂) (y : Data x) (j : B₂) :
    (check x).law b (y,j) = feeds x y * parts x y (b+j) := by
  rw [check_law,FD.join_apply]
  have he : b + (b+j) = j := by rw [← add_assoc,bit_twice,zero_add]
  exact congrArg (feeds x y * ·) (show (FD.map (parts x y) (b+·)) j = _ from by
    simpa only [he] using (parts x y).map_apply_inj (b+·) (add_right_injective b) (b+j))

theorem check_observed : (check x).observed = (feeds x).tensor fair := by
  apply FD.ext_E
  intro f
  change (Data x × B₂) → ℝ at f
  change (fair.bind (check x).law).E f = _
  rw [funext (check_law x),FD.bind_E,FD.tensor_E]
  simp only [FD.join_E]
  rw [fair.swap (feeds x)]
  apply FD.agree
  intro y
  simp only [FD.map_E]
  rw [fair.swap (givenData x y)]
  exact ((givenData x y).agree (f:=fun a ↦ fair.E fun b ↦ f (y,b+par a))
    (g:=fun _ ↦ fair.E fun b ↦ f (y,b)) (fun a ↦ fair_shift (par a) (fun b ↦ f (y,b)))).trans
      ((givenData x y).const _)

theorem check_posterior (y : Data x) (j b : B₂) (hy : 0 < feeds x y) :
    (check x).posterior (y,j) b = parts x y (b+j) := by
  have he := (check x).back b (y,j)
  rw [check_observed,FD.tensor_apply,fair_apply,check_mass] at he
  apply mul_left_cancel₀ hy.ne'
  linarith only [he]

theorem check_bias (y : Data x) (j : B₂) (hy : 0 < feeds x y) :
    ((check x).bias (y,j):ℝ) = spins j * ((parts x y).magnetic:ℝ) := by
  change (check x).posterior (y,j) 0 - (check x).posterior (y,j) 1 =
    spins j * (parts x y 0 - parts x y 1)
  rw [check_posterior _ _ _ _ hy,check_posterior _ _ _ _ hy]
  revert j
  apply bin_case
  · simp
  · rw [spin_one,zero_add,bit_twice]
    ring

/-- Any even test on the check message can be evaluated before the syndrome. -/
theorem check_even (f : ℝ → ℝ) :
    (check x).observed.E (fun z ↦ f (((check x).bias z:ℝ)^2)) =
      (feeds x).E (fun y ↦ f (∏ i, ((x i).bias (y i):ℝ)^2)) := by
  rw [check_observed,FD.tensor_E]
  apply FD.agree_pos
  intro y hy
  simp only [check_bias x y _ hy,mul_pow,spin_sq,one_mul,par_mag,prod_pow,FD.const]

theorem check_moment (j : ℕ) :
    moment (check x).spectrum j = ∏ i, moment (x i).spectrum j := by
  rw [spectrum_moment, check_even x (fun r ↦ r^(j+1))]
  simp only [spectrum_moment, ← prod_pow]
  exact FD.pi_E_prod (fun i ↦ (x i).observed) (fun i y ↦ (((x i).bias y:ℝ)^2)^(j+1))

end Ch
end
end Capacity

