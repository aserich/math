module
public import RowLP.Exchangeable
public import Robustness.InformationMargin

@[expose] public section
open MultiView.Many MultiView.Gaussian MultiView.Information
open Matrix RowLP Finset Filter Topology ProbabilityTheory MeasureTheory Real
open scoped MatrixOrder
noncomputable section
namespace RowLP.Common
variable {V D I : Type*} [Fintype V] [LinearOrder V] [Fintype D] [DecidableEq D]
  [Fintype I] [DecidableEq I] {ρ h : ℝ}
open RowLP.Stability
variable [Nontrivial V]

omit [Nontrivial V] in
theorem signed_cut (B : Finset V) :
    boundary (energy (Raw.normalized (equi V D ρ))) B =
    (B.card:ℝ) * Bᶜ.card * (Fintype.card D * ρ^2) := by
  rw [normalized,show energy (equi V D ρ) = fun _ => Fintype.card D * ρ^2 by
    funext p;rw [energy,pairs_eq,energy_common],complete_cut]

def level (V D : Type*) [Fintype V] [Fintype D] (ρ : ℝ) :=
  ((Fintype.card V:ℝ)-1) * (Fintype.card D * ρ^2)

theorem minimum (v : V) :
    Minimum (equi V D ρ) {v} (level V D ρ) := by
  obtain ⟨j,hj⟩ := exists_ne v
  have hn : ({v}:Finset V) ≠ univ := fun h =>
    hj (mem_singleton.mp (h.symm ▸ mem_univ j))
  refine ⟨singleton_nonempty _,hn,?_,fun U hu hs => ?_⟩
  · rw [signed_cut,card_compl,card_singleton,Nat.cast_sub (Fintype.card_pos),
        Nat.cast_one,one_mul];rfl
  · rw [signed_cut,← complete_cut]
    exact lower_cut (by positivity) _ hu hs

variable (d : ℕ → ℕ) (u : ℕ → ℝ)

def covariance (V : Type*) [LinearOrder V] (n : ℕ) := equi V (Fin (d n)) (u n)

omit [Nontrivial V] in
theorem assumptions (ht : Tendsto u atTop (𝓝 0)) :
    (∀ᶠ n in atTop, (covariance d u V n).PosDef) ∧
    ∀ h : ℝ, 0 < h → ∀ᶠ n in atTop, Small (Raw.normalized (covariance d u V n)) h := by
  constructor
  · have hs := (ht.const_mul ((Fintype.card V:ℝ)-1)).const_add 1
    rw [mul_zero,add_zero] at hs
    filter_upwards [ht.eventually_lt_const zero_lt_one,hs.eventually_const_lt zero_lt_one]
      with n h hn using equi_pos h hn
  · intro h hh
    have hu := ht.abs.const_mul ((Fintype.card V:ℝ)-1)
    rw [abs_zero,mul_zero] at hu
    filter_upwards [hu.eventually_le_const hh] with n hn
    rw [covariance,normalized]
    intro x
    exact (small x).trans (mul_le_mul_of_nonneg_right hn (self_nonneg x))

/-- Both signs of ρ are allowed. The competitor ranges over the
whole ordinary LP, with the original covariance-block score. -/
theorem signed_recovery (r : V) (ht : Tendsto u atTop (𝓝 0)) {b : ℝ}
    (hb : 4 < ((Fintype.card V:ℝ) - 1)*b)
    (hs : ∀ᶠ n : ℕ in atTop, b * log n ≤ (d n:ℝ)*(u n)^2) :
    Tendsto (fun n =>
      (stdGaussian (EuclideanSpace ℝ (Fin n × V × Fin (d n)))).real
        {x | ∃ σ : V → Equiv.Perm (Fin n),
          let Y := display σ (synth (Fin n) (covariance d u V n) *ᵥ x.ofLp)
          let w := linear (blocks _ (u n)) Y
          let p := Statement.planted r σ
          ¬(Statement.admissible p ∧ ∀ z, Statement.admissible z → z ≠ p →
            value w z < value w p)}) atTop (𝓝 0) := by
  obtain ⟨hp,hw⟩ := assumptions (V:=V) d u ht
  let c := ((Fintype.card V:ℝ)-1)*b
  let a := fun n => level V (Fin (d n)) (u n)
  have he : ∀ᶠ n : ℕ in atTop, (4+(c-4))*log n ≤ a n := by
    filter_upwards [hs] with n hn
    have hcard : (1:ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
    unfold a c level
    rw [add_sub_cancel,Fintype.card_fin,mul_assoc]
    exact mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hcard)
  have hc : 0 < c := by unfold c; linarith
  obtain ⟨z,hz,hz'⟩ : ∃ z : ℝ, 0 < z ∧ (1+z)^2 < c/4 := by
    have hi : ∀ᶠ z : ℝ in 𝓝[>] 0, (1+z)^2 < c/4 :=
      (show Continuous (fun z : ℝ => (1+z)^2) by fun_prop).continuousWithinAt.eventually
        (gt_mem_nhds (by unfold c;norm_num;linarith))
    exact ((show ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z from self_mem_nhdsWithin).and hi).exists
  have h := sharp r _ hp hw (B:=fun _ => {r})
    (Eventually.of_forall fun _ => minimum r) (sub_pos.mpr hb) he hz
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ h
  filter_upwards [he,eventually_gt_atTop (1:ℕ)] with n ha hn
  rw [add_sub_cancel] at ha
  have hl := log_pos (show (1:ℝ) < n by exact_mod_cast hn)
  have han := (mul_pos hc hl).trans_le ha
  have ht' : 0 ≤ a n/2-(1+z)*√(a n*log n) := by
    have h₁ := mul_le_mul_of_nonneg_right hz'.le hl.le
    have h₂ := mul_le_mul_of_nonneg_left h₁ han.le
    have h₃ := mul_le_mul_of_nonneg_left ha han.le
    have hsq : ((1+z)*√(a n*log n))^2 ≤ (a n/2)^2 := by
      rw [mul_pow,sq_sqrt (by positivity)]
      linarith only [h₂,h₃]
    exact sub_nonneg.mpr (le_of_sq_le_sq hsq (by positivity))
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro x ⟨σ,bad⟩
  refine ⟨σ,fun good => bad ⟨good.1.1,?_⟩⟩
  intro Z hZ hne
  have hgap := good.1.2 Z hZ hne
  rw [covariance,score_eq] at hgap
  apply sub_pos.mp
  rw [← value_sub]
  exact lt_of_le_of_lt (mul_nonneg ht' (sum_nonneg fun _ _ => abs_nonneg _)) hgap
end RowLP.Common
