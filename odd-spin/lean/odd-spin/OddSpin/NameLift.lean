module
public import OddSpin.EmpiricalMoment

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
namespace OddSpin.Tree
noncomputable section
open Replica


/-! # From arbitrary projected moments to a law on laws

Condition on N blocks of N leaves. The projected law of a small
set of coordinates does not depend on the rest of this allocation.
-/

open Topology
variable {N n : ℕ} {m : ℝ} {x : ℕ → Shape → ℝ}

def labels (b : Labels n) : Names :=
  fun i => if hi : i < n then b ⟨i,hi⟩ else 0

@[simp] lemma labels_eq (b : Labels n) (i : Fin n) : labels b i = (b i).val := by
  simp [labels]

def rename (b : Labels n) (g k : Fin n → Fin N) : Names :=
  fun i => if hi : i < n then (g (b ⟨i,hi⟩)).val * N + (k ⟨i,hi⟩).val else 0

lemma rename_at (b : Labels n) (g k : Fin n → Fin N) (i : ℕ) (hi : i<n) :
    rename b g k i = (g (b ⟨i,hi⟩)).val * N + (k ⟨i,hi⟩).val := by simp [rename,hi]

lemma rename_div (b : Labels n) (g k : Fin n → Fin N) (i : ℕ) (hi : i<n) :
    rename b g k i / N = (g (b ⟨i,hi⟩)).val := by
  have hk := (k ⟨i,hi⟩).isLt
  rw [rename_at _ _ _ _ hi,mul_comm, Nat.mul_add_div (show 0 < N by omega),Nat.div_eq_of_lt hk,add_zero]

lemma rename_inj (b : Labels n) {g k : Fin n → Fin N} (hk : Function.Injective k) :
    InjOn (rename b g k) (Iio n) := by
  intro i hi j hj h
  have h₀ := congrArg (· / N) h
  rw [rename_div _ _ _ _ hi,rename_div _ _ _ _ hj] at h₀
  rw [rename_at _ _ _ _ hi,rename_at _ _ _ _ hj,h₀] at h
  exact congrArg Fin.val (hk (Fin.ext (Nat.add_left_cancel h)))

lemma rename_small (b : Labels n) (g k : Fin n → Fin N) :
    ∀ i < n, rename b g k i < N*N := by
  intro i hi
  rw [rename_at _ _ _ _ hi]
  refine (Nat.add_lt_add_left (k ⟨i,hi⟩).isLt _).trans_le ?_
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ (g _).isLt

def arrayNames (N : ℕ) : Names := fun i => i / N

lemma rename_pat (b : Labels n) {g k : Fin n → Fin N} (hg : Function.Injective g) :
    ∀ i < n, ∀ j < n,
    (labels b i = labels b j ↔
      arrayNames N (rename b g k i) = arrayNames N (rename b g k j)) := by
  intro i hi j hj
  simp only [arrayNames,rename_div _ _ _ _ hi,rename_div _ _ _ _ hj,labels,
    dite_eq_left hi,dite_eq_left hj,Fin.val_inj,hg.eq_iff]

def Rows (m : ℝ) (x : ℕ → Shape → ℝ) :=
  ∀ N : ℕ, 0 < N → ∃ μ : ProbabilityMeasure (Picture N),
    ∀ (n : ℕ), 0 < n → Even n → n ≤ N → ∀ (b : Labels n) (g k : Fin n → Fin N),
    Function.Injective g → Function.Injective k →
    (∫ s, word b g k s ∂μ.toMeasure) =
      given (N*N) m (arrayNames N) (fun U => x n (pick n (rename b g k) U))

def ValidFamily (x : ℕ → Shape → ℝ) :=
  ∀ n, 0 < n → Even n → Measurable (x n) ∧ ∀ T, |x n T| ≤ 1

lemma given_le {f : Shape → ℝ} (h : ∀ T, |f T| ≤ 1) (b : Names) :
    |given n m b f| ≤ 1 := by
  rw [given,abs_div,mass_eq,abs_of_nonneg measureReal_nonneg]
  rcases (measureReal_nonneg (μ:=law n) (s:={T | Pattern n m b T})).eq_or_lt with hs|hs
  · rw [← hs]; simp
  rw [div_le_iff₀ hs,one_mul]
  have hh := norm_integral_le_of_norm_le_const (f:=f) (C:=1) (μ:=slice n m b)
    (by filter_upwards with T; exact (Real.norm_eq_abs _).trans_le (h T))
  simpa [slice] using hh

theorem projecting (hm : m ∈ Ioo (0:ℝ) 1) (hx : ValidFamily x) (he : Rows m x) :
    ∃ z : Directing, ∀ (n : ℕ), 0 < n → Even n → ∀ b : Labels n,
      mixed b z = given n m (labels b) (x n) := by
  choose μ hμ using he
  let ν : ℕ → Directing := fun N => panel (μ (N+1) (Nat.succ_pos _)).toMeasure
  obtain ⟨z,φ,hs,ht⟩ := directing_seq ν
  refine ⟨z,fun n hn hen b => ?_⟩
  obtain ⟨hf,hb⟩ := hx n hn hen
  have hp : ∀ᶠ N : ℕ in atTop, |mixed b (ν N) - given n m (labels b) (x n)| ≤
      4 * (n:ℝ)^2 / ((N:ℝ)+1) := by
    filter_upwards [eventually_ge_atTop n] with N hN
    rw [← Nat.cast_succ]
    apply empirical_error _ _ (given_le hb _)
    intro g k hg hk
    rw [hμ _ _ _ hn hen (by omega) b g k hg hk]
    exact given_sample hn (by nlinarith) hm (rename_small _ _ _) (rename_inj b hk)
      (rename_pat b hg) hf hb
  have ht' := ((mixed_cont b).continuousAt.tendsto.comp ht).sub_const (given n m (labels b) (x n))
  have h₀ := tendsto_const_nhds (x:=4*(n:ℝ)^2) |>.div_atTop
    (show Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop from
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)
  have hlim := le_of_tendsto_of_tendsto ht'.abs (h₀.comp hs.tendsto_atTop)
    (hs.tendsto_atTop.eventually hp)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hlim (abs_nonneg _)))


end
end OddSpin.Tree
