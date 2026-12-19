module
public import Robustness.Perturb

@[expose] public section
namespace RowLP.Stability
open MultiView.Many MultiView.Gaussian MultiView.Information
open Finset hiding diag
open Matrix Real Filter Topology ProbabilityTheory MeasureTheory
noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]


/-! The infimum of normalized loss. A real lower bound and a concrete
competitor ensure that neither side relies on conventions for an empty set. -/

variable {I D : Type*} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {C : Joint V D} {B : Finset V} {lo hi : ℝ} {w z p : Tuple V I → ℝ}

def ratios (p w : Tuple V I → ℝ) : Set ℝ :=
  {u | ∃ z, Statement.admissible z ∧ z ≠ p ∧ u = (value w p - value w z) / distance z p}

def margin (p w : Tuple V I → ℝ) := sInf (ratios p w)

omit [DecidableEq I] in
theorem distance_pos (hn : z ≠ p) : 0 < distance z p := by
  obtain ⟨e,he⟩ := Function.ne_iff.mp hn
  exact lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr he)) (single_le_sum
    (f:=fun a => |z a-p a|) (fun _ _ => abs_nonneg _) (mem_univ e))

theorem ratio_low (hs : Secure p w lo) : ∀ x ∈ ratios p w, lo ≤ x := by
  rintro _ ⟨z,hz,hn,rfl⟩
  have hh := hs.2 z hz hn
  rw [value_sub] at hh
  exact (le_div_iff₀ (distance_pos hn)).mpr hh.le

theorem limits {r : V} {σ : Orders V I} (hs : Bracket r σ w B lo hi) :
    let p := Statement.planted r σ
    (ratios p w).Nonempty ∧ BddBelow (ratios p w) ∧ lo ≤ margin p w ∧ margin p w < hi := by
  obtain ⟨good,i,j,_,hz,hn,hd,hc⟩ := hs
  rw [value_sub] at hc
  let p := Statement.planted r σ
  let z := plan σ (switched r B i j)
  let m := (value w p-value w z)/distance z p
  have hm : m ∈ ratios p w := ⟨z,hz,hn,rfl⟩
  have hne : (ratios p w).Nonempty := ⟨_,hm⟩
  have hbd : BddBelow (ratios p w) := ⟨_,ratio_low good⟩
  refine ⟨hne,hbd,le_csInf hne (ratio_low good),lt_of_le_of_lt (csInf_le hbd hm) ?_⟩
  apply (div_lt_iff₀ (distance_pos hn)).mpr
  rw [show distance z p = 4 from hd,mul_comm hi]
  exact hc

theorem accuracy {r : V} {σ : Orders V I} {m R : ℝ} (h : Bracket r σ w B (m-R) (m+R)) :
    |margin (Statement.planted r σ) w - m| ≤ R := by
  obtain ⟨_,_,h1,h2⟩ := limits h
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem margin_control (r : V) (σ : Orders V I) (w : Tuple V I → ℝ)
    {g : ℝ} (hg : 0 ≤ g) (ht : g < margin (Statement.planted r σ) w) :
    ∀ w', (∀ e, |w' e - w e| ≤ g) →
      ∀ z, Statement.admissible z → z ≠ Statement.planted r σ →
      value w' z < value w' (Statement.planted r σ) := by
  apply (perturbation_iff r σ w hg).mp
  have hp := relabel σ (diagonal_rows r)
  refine ⟨by rw [same_truth];exact ⟨hp.nonneg,hp.rows⟩,?_⟩
  intro z hz hn
  rw [value_sub]
  have bd : BddBelow (ratios (Statement.planted r σ) w) := by
    by_contra hb
    unfold margin at ht
    rw [Real.sInf_of_not_bddBelow hb] at ht
    exact (not_lt_of_ge hg) ht
  exact (lt_div_iff₀ (distance_pos hn)).mp (ht.trans_le (csInf_le bd ⟨z,hz,hn,rfl⟩))


theorem margin_exceeded (r : V) (σ : Orders V I) (w : Tuple V I → ℝ)
    (hs : (ratios (Statement.planted r σ) w).Nonempty)
    {g : ℝ} (ht : margin (Statement.planted r σ) w < g) :
    let p := Statement.planted r σ
    ∃ z, Statement.admissible z ∧ z ≠ p ∧ value (erode w p g) p < value (erode w p g) z := by
  obtain ⟨_,⟨z,hz,hn,rfl⟩,h⟩ := exists_lt_of_csInf_lt hs ht
  refine ⟨z,hz,hn,?_⟩
  apply sub_neg.mp
  rw [erode_value r σ w g hz]
  exact sub_neg.mpr ((div_lt_iff₀ (distance_pos hn)).mp h)

variable {D' : ℕ → Type*} [∀ n, Fintype (D' n)] [∀ n, DecidableEq (D' n)]
    (r : V) (C' : ∀ n, Joint V (D' n))
    (pop : ∀ᶠ n in atTop, (C' n).PosDef)
    (weak : ∀ h : ℝ, 0 < h → ∀ᶠ n in atTop, MultiView.Information.Small (Raw.normalized (C' n)) h)

include pop weak in
theorem asymptotic {B : ℕ → Finset V} {a : ℕ → ℝ}
    (cut : ∀ᶠ n in atTop, Minimum (C' n) (B n) (a n))
    {ε : ℝ} (he : 0 < ε) (sep : ∀ᶠ n : ℕ in atTop, (4+ε)*log n ≤ a n)
    {z : ℝ} (hz : 0 < z) :
    Tendsto (fun n =>
      (stdGaussian (EuclideanSpace ℝ (Fin n × V × D' n))).real
        {x | ∃ σ : V → Equiv.Perm (Fin n),
          let Y := display σ (synth (Fin n) (C' n) *ᵥ x.ofLp)
          let p := Statement.planted r σ
          let w := Statement.score (C' n) Y
          ¬((ratios p w).Nonempty ∧ BddBelow (ratios p w) ∧
            |margin p w - (a n/2-√(a n*log n))| ≤ z*√(a n*log n))})
      atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    (sharp r C' pop weak cut he sep hz)
  filter_upwards with n
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro x ⟨σ,bad⟩
  refine ⟨σ,fun h => bad ⟨(limits h).1,(limits h).2.1,?_⟩⟩
  apply accuracy (B:=B n)
  convert h using 1 <;> ring

end
end RowLP.Stability

