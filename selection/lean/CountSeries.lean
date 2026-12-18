module
public import Selection.EntropyStatement
public import Mathlib.Probability.Distributions.Poisson.Basic

@[expose] public section
open Selection Real Finset MeasureTheory ProbabilityTheory
noncomputable section
namespace Sparse.Counts
variable {S : Type} [Fintype S] {a b : ℝ} {K : Rate S} {v u : S → ℝ}
def pm (r : ℝ) (m : ℕ) := (poissonMeasure r.toNNReal).real {m}

theorem pm_eq {r : ℝ} (hr : 0 ≤ r) (m : ℕ) :
    pm r m = exp (-r) * r^m / m.factorial := by
  rw [pm,poissonMeasure_real_singleton,Real.coe_toNNReal _ hr]

theorem ent_nn (p : Selection.Dist S) : 0 ≤ entropy p := by
  apply neg_nonneg.mpr
  exact sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (p.nn i)
    (log_nonpos (p.nn i) (p.le i))

theorem one_count (p : Selection.Dist S) (hu : 0 ≤ u) (ha : 0 ≤ a)
    (hb : 1 ≤ b) (hv : v ∈ box S 0 b) (hs : Valid K b) :
    HasSum (fun m => observe K (weighted p entropy) (fun x => u x * pm (a*v x) m))
      (observe (a • point v + K) (weighted p entropy) u) := by
  let L : Rate S := a • point v
  let F := observe K (weighted p entropy)
  have hl : Valid L b := (Valid.point hb hv).scale ha
  have hf : Growth F := hs.observe_growth (growth_weighted p entropy_ct)
  rw [hl.observe_rate hs (growth_weighted p entropy_ct)]
  refine ((hl.series_sm hf (u * drift L)).hasSum.mul_left (exp (-mass L))).congr_fun ?_
  intro m
  have hw : word (fun _ : Fin m => v) = v^m := by ext i; simp [word]
  have hstep : steps L m F (u * drift L) =
      a^m * F ((u * drift L) * v^m) := by
    rw [show L = a • point v from rfl, (point_reg v).steps_scale m hf.ct,
      steps,batch_point,hw]
  have hu' : 0 ≤ (u * drift L) * v^m :=
    mul_nonneg (mul_nonneg hu (drift_nn _)) (pow_nonneg (box_nn hv) _)
  have hvec : (fun x => u x * pm (a*v x) m) =
      (exp (-mass L)*a^m/(m.factorial:ℝ)) • ((u * drift L) * v^m) := by
    ext x
    rw [pm_eq (mul_nonneg ha (hv x).1),mul_pow]
    simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Pi.pow_apply,drift,L,mass,
      point,mul_one]
    rw [show -(a*v x) = -a + a*(1-v x) by ring,exp_add]
    ring
  rw [hvec,hs.observe_pay_scale p entropy_ct hu' (by positivity),series,hstep]
  unfold F
  ring

theorem aggregate {I J : Type} {f : I × J → ℝ} {g : I → ℝ} {r : ℝ}
    (hn : 0 ≤ f) (h : ∀ i, HasSum (fun j => f (i,j)) (g i)) (hg : HasSum g r) :
    HasSum f r := by
  have hs : Summable f := (summable_prod_of_nonneg hn).mpr
    ⟨fun i => (h i).summable,hg.summable.congr fun i => (h i).tsum_eq.symm⟩
  exact (hs.hasSum.prod_fiberwise h).unique hg ▸ hs.hasSum

theorem family (p : Selection.Dist S) (ha : 0 ≤ a) (hb : 1 ≤ b)
    {n : ℕ} (V : Fin n → S → ℝ) (hv : ∀ i, V i ∈ box S 0 b) (hu : 0 ≤ u) :
    HasSum (fun y : Fin n → ℕ =>
      weighted p entropy (fun x => u x * ∏ i, pm (a*V i x) (y i)))
      (observe (∑ i, a • point (V i)) (weighted p entropy) u) := by
  induction n generalizing u with
  | zero =>
    simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    let K := ∑ i : Fin n, a • point (V i.succ)
    have hs : Valid K b := valid_sum _ hb fun i _ => (Valid.point hb (hv i.succ)).scale ha
    apply (Fin.consEquiv (fun _ : Fin (n+1) => ℕ)).hasSum_iff.mp
    refine aggregate ?_ ?_ (one_count p hu ha hb (hv 0) hs)
    · intro y
      exact mul_nonneg (total_nn (cone_nn _)) (ent_nn _)
    · intro m
      refine (ih (fun i => V i.succ) (fun i => hv i.succ)
        (u:= fun x => u x * pm (a*V 0 x) m)
        (fun i => mul_nonneg (hu i) measureReal_nonneg)).congr_fun ?_
      intro y
      simp [Fin.prod_univ_succ, Fin.consEquiv,mul_assoc]
end Sparse.Counts
