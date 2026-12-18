module
public import Bethe.Extinction

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Labels Address
variable (T : Tree) {c : ℝ} (hc : 0 < c)

include hc in
theorem reward_theta {w : ℝ} (hw : 0 ≤ w) :
    reward w (theta c w) = baseBond c w + theta c w*log (1+c) := by
  rcases hw.eq_or_lt with he|hp
  · simp [← he,reward,theta,h,baseBond]
  have h₁ : 1-theta c w = (1+c)/(1+c+w) := by unfold theta;field_simp;ring
  have h₂ : 1+w/(1+c) = (1+c+w)/(1+c) := by field_simp
  have h₃ : log (theta c w) = log w - log (1+c+w) := log_div hp.ne' (by positivity)
  have h₄ : log (1-theta c w) = log (1+c) - log (1+c+w) := by
    rw [h₁,log_div (by positivity) (by positivity)]
  unfold reward h negMulLog baseBond
  rw [h₃,h₄,h₂,log_div (by positivity) (by positivity),log_div (by positivity) (by positivity)]
  ring

theorem bond_degree (v : T.V) :
    (∫ z, ((T.bonds hc).degree (v,z):ℝ) ∂law) =
      ∑ i ∈ T.ports v, theta c (T.w v i) := by
  let E (i : ℕ) := {z | (T.percolate hc).kept (v,z) i}
  have hm (i) : MeasurableSet (E i) := (T.toss_reads hc v i).meas
  have hd (z : Ω) : ((T.bonds hc).degree (v,z):ℝ) =
      ∑ i ∈ T.ports v, (E i).indicator (1:Ω → ℝ) z := by
    change (((T.ports v).filter ((T.percolate hc).kept (v,z))).card:ℝ) = _
    simp [E,Set.indicator]
  rw [funext hd,integral_finsetSum (T.ports v) (f:=fun i => (E i).indicator (1:Ω → ℝ))
    (fun i _ => (integrable_const 1).indicator (hm i))]
  exact sum_congr rfl fun i _ => (integral_indicator_one (hm i)).trans (T.kept_prob hc v i)

theorem expected_degree (hf : T.FiniteMean) :
    (∫ x, ((T.bonds hc).degree x:ℝ) ∂(T.bonds hc).μ) =
      ∫ v, T.star (fun v i => theta c (T.w v i)) v ∂T.μ := by
  refine (integral_prod (fun x : T.V × Ω => ((T.bonds hc).degree x:ℝ))
    (μ:=T.μ) (ν:=law) ((T.percolate hc).finite hf)).trans ?_
  exact integral_congr_ae (Eventually.of_forall (T.bond_degree hc))

theorem zero_field_mass (hb : ∀ v, T.b v = 0) (v : T.V) : T.fieldSum v = 0 := by
  let f (z : T.V) := ENNReal.ofReal (T.b z)
  have he (n i) (x : T.V) : T.branch f n x i = 0 := by
    induction n generalizing i x with
    | zero => rfl
    | succ n ih =>
      simp only [branch,flip,ih,sum_const_zero,add_zero]
      simp [f,hb]
  have hh (x : T.V) (i) : T.half f x i = 0 := by simp [half,he]
  change f v + ∑ i ∈ T.ports v, T.half f (T.move v i) (T.back v i) = 0
  simp only [hh,sum_const_zero,add_zero]
  simp [f,hb]

theorem bond_gain (hb : ∀ v, T.b v = 0) :
    (∫ x, (T.percolate hc).gain c x ∂T.seeds.μ) =
      (∫ x, (T.bonds hc).reciprocal x ∂(T.bonds hc).μ) * log (1+c) := by
  rw [← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have he : (T.bonds hc).fieldSum x = 0 :=
    (T.bonds hc).zero_field_mass (fun z => hb z.1) x
  change T.b x.1 + (T.bonds hc).correction c x = _
  unfold correction;rw [he,hb];simp

variable {W : ℝ}

include hc in
theorem theta_int (hf : T.FiniteMean) :
    Integrable (T.star (fun v i => theta c (T.w v i))) T.μ :=
  T.star_int hf (fun i => (T.mw i).div (measurable_const.add (T.mw i))) fun v i _ =>
    (abs_of_nonneg (theta_unit hc (T.hw v i)).1).trans_le (theta_unit hc (T.hw v i)).2

include hc in
theorem base_int (hW : T.Bounded W) (hf : T.FiniteMean) :
    Integrable (T.star (fun v i => baseBond c (T.w v i))) T.μ := by
  have hx : T.Trial c (fun _ => floorProb c) := ⟨measurable_const,fun _ => floor_allowed hc⟩
  have he : T.edge c (fun _ => floorProb c) = fun v i => baseBond c (T.w v i) :=
    funext fun _ => funext fun _ => floor_edge hc (T.hw _ _)
  rw [← he];exact hx.edge_int hc hW hf

theorem theta_score (x : T.V × Ω) :
    T.seeds.star (T.percolate hc).pay x =
      T.star (fun v i => baseBond c (T.w v i)) x.1 +
      T.star (fun v i => theta c (T.w v i)) x.1 * log (1+c) := by
  unfold star;rw [sum_mul,← sum_add_distrib]
  exact sum_congr rfl fun i _ => reward_theta hc (T.hw x.1 i)

theorem theta_finite (hW : T.Bounded W) (hf : T.FiniteMean) :
    (T.percolate hc).finiteScore := by
  have hi := (T.base_int hc hW hf).add ((T.theta_int hc hf).mul_const (log (1+c)))
  exact (measurePreserving_fst (ν:=law)).integrable_comp_of_integrable hi |>.congr
    (Eventually.of_forall fun x => (T.theta_score hc x).symm)

theorem bond_reward (hW : T.Bounded W) (hf : T.FiniteMean) :
    (∫ x, T.seeds.star (T.percolate hc).pay x ∂T.seeds.μ) =
      (∫ v, T.star (fun v i => baseBond c (T.w v i)) v ∂T.μ) +
      (∫ x, ((T.bonds hc).degree x:ℝ) ∂(T.bonds hc).μ) * log (1+c) := by
  let g v := T.star (fun v i => baseBond c (T.w v i)) v +
    T.star (fun v i => theta c (T.w v i)) v * log (1+c)
  refine (integral_congr_ae (Eventually.of_forall (T.theta_score hc))).trans ?_
  change (∫ x, g x.1 ∂T.μ.prod law) = _
  rw [integral_fun_fst g,probReal_univ,one_smul,T.expected_degree hc hf]
  unfold g
  rw [integral_add (T.base_int hc hW hf) ((T.theta_int hc hf).mul_const _),integral_mul_const]

/-- Corollary 9, exact identity for independent bonds. -/
theorem percolation_value (hW : T.Bounded W) (hf : T.FiniteMean) (hb : ∀ v, T.b v = 0) :
    (T.percolate hc).value c = T.B₀ c +
      log (1+c)/2 * (∫ x, (T.bonds hc).surplus x ∂(T.bonds hc).μ) := by
  rw [Decision.value,T.bond_gain hc hb,T.bond_reward hc hW hf,
    (T.bonds hc).mass_identity ((T.percolate hc).finite hf),B₀]
  ring

theorem percolation_strict (hW : T.Bounded W) (hf : T.FiniteMean) (hb : ∀ v, T.b v = 0)
    (hs : 0 < T.percolation hc) : T.B₀ c < (T.percolate hc).value c := by
  rw [T.percolation_value hc hW hf hb]
  exact lt_add_of_pos_right _ (mul_pos (half_pos (log_pos (by linarith))) (T.excess_pos hc hW hf hs))

end
end Bethe.Tree
