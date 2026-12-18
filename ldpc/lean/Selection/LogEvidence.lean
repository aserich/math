module
public import Selection.Deviation

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

section
variable {S : Type} [Fintype S] {L : Rate S} {B b V : ℝ}

theorem Valid.clip_approx (r : Valid L b) (p : Dist S) (hB : 1 ≤ B) (c : ℝ) :
    observe L (logDev c) p ≤ trueAv p L (fun x => |clipLog B x - c|) +
      B⁻¹ * observe L (fun u => 1 + total u ^ 2) p := by
  have ht := ((clipLog_bt hB).sub (bt_const c)).abs.truth (S := S)
  have hg := (growth_const (S := S) 1).add growth_total_sq
  rw [trueAv,← r.observe_left hg.ct,← r.observe_add ht (hg.left B⁻¹)]
  refine r.observe_le (growth_logDev c) (ht.add (hg.left B⁻¹)) p.nn fun u hu => ?_
  unfold logDev score
  have hn := total_nn hu
  have hh := clipLog_error hB hn
  have hx : |total u * clipLog B (total u) - c * total u| =
      total u * |clipLog B (total u) - c| := by
    rw [mul_comm c,← mul_sub,abs_mul,abs_of_nonneg hn]
  exact (abs_sub_le _ (total u * clipLog B (total u)) _).trans
    ((add_le_add hh hx.le).trans_eq (add_comm _ _))

/-- Remove the clipping using a second moment at the *fixed* finite size.
    No moment bound uniform in graph size is needed for this limit. -/
theorem Valid.err_bound (r : Valid L b) (p : Dist S)
    (h : ∀ B : ℝ, 1 ≤ B →
      trueAv p L (fun y => (clipLog B y)^2) ≤ (trueAv p L (clipLog B))^2 + V) :
    err p L ≤ 2 * Real.sqrt V := by
  by_contra! hgap
  let ε := (err p L - 2*Real.sqrt V)/4
  have he : 0 < ε := by unfold ε; linarith
  let M := observe L (fun u => 1 + total u^2) p
  let B := max 1 (M/ε)
  have hb : 1 ≤ B := le_max_left _ _
  have hx := (div_le_iff₀ he).mp (show M/ε ≤ B from le_max_right _ _)
  have hm : B⁻¹ * M ≤ ε := by
    rw [← div_eq_inv_mul,div_le_iff₀ (zero_lt_one.trans_le hb),mul_comm]
    exact hx
  let c := trueAv p L (clipLog B)
  have h1 := r.center_error p c
  have h2 := r.clip_approx p hb c
  have h3 := r.true_deviation p (clipLog_bt hb) (h B hb)
  change trueAv p L (fun y => |clipLog B y - c|) ≤ Real.sqrt V at h3
  unfold M ε at hm
  linarith
end

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L : Rate Q} {R : Rate (Config Q n)}

theorem Marked.clip_variance (r : Marked R a b) (ha : 0 < a) (p : Dist Q)
    (hI : InfluenceBound R I) {B : ℝ} (hB : 1 ≤ B) :
    trueAv (iid p n) R (fun y => (clipLog B y)^2) ≤
      (trueAv (iid p n) R (clipLog B))^2 + n * (logJump a b*I)^2 +
      2 * (logJump a b)^2 * (b * mass R) := by
  have hf := clipLog_bt hB
  rw [trueAv,trueAv,r.conditional _ hf.sq,r.conditional _ hf]
  exact r.mixture_variance p hI (hf.comp (E_vector_ct (iid p n)))
    (logJump_nn _ _) (clip_insertion _ hB ha r.ge) _ (drift_nn _)

def errCoeff (a b I M : ℝ) :=
  2 * Real.sqrt ((logJump a b*I)^2 + 2*(logJump a b)^2 * (b * M))

theorem Marked.log_evidence (r : Marked R a b) (ha : 0 < a) (p : Dist Q)
    (hI : InfluenceBound R I) (hm : mass R ≤ n * M) :
    err (iid p n) R ≤ errCoeff a b I M * Real.sqrt n := by
  let C := (logJump a b*I)^2 + 2*(logJump a b)^2 * (b * M)
  have hv : err (iid p n) R ≤ 2 * Real.sqrt (n * C) := by
    refine r.err_bound _ (fun B hB => (r.clip_variance ha p hI hB).trans ?_)
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm r.nn)
      (show 0 ≤ 2*(logJump a b)^2 by positivity)
    unfold C
    linarith
  rw [Real.sqrt_mul (Nat.cast_nonneg _),mul_comm (Real.sqrt (n:ℝ)),← mul_assoc] at hv
  exact hv

end
end Selection

