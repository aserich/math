module
public import Selection.Increment

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S : Type} [Fintype S] {p q : Dist S} {L K : Rate S} {a b : ℝ}
  {u v : S → ℝ} {f g : Dist S → ℝ}

variable {X : Type} [TopologicalSpace X]

theorem Rules.average {E : Eval X} (r : Rules E) (p : Dist S)
    {w : S → X → ℝ} (hw : ∀ i, Continuous (w i)) :
    E (fun x => p.E fun i => w i x) = p.E fun i => E (w i) := by
  unfold Dist.E
  rw [r.sum univ (f := fun i x => p i * w i x)
    (fun i _ => continuous_const.mul (hw i))]
  exact sum_congr rfl fun i _ => r.left _ (hw i)

theorem sumDrift (r : Regular L) (p : Dist S) :
    p.E (fun i => L fun v => 1 - v i) = L (fun v => 1 - p.E v) := by
  rw [← r.average p (w := fun i v => 1-v i)
    (fun i => continuous_const.sub (continuous_apply i))]
  exact congrArg L (funext fun v => by rw [p.sub,p.const])

def ridge (v : S → ℝ) (p : Dist S) := phi (p.E v)
def gain (L : Rate S) (p : Dist S) := L fun v => ridge v p
def probe (μ : Trial S) (v : S → ℝ) := av μ (ridge v)

theorem ridge_ct : Continuous (Function.uncurry (ridge (S := S))) :=
  phi_ct.comp (Dist.continuous_E continuous_snd fun i => (continuous_apply i).comp continuous_fst)

theorem ridge_p (v : S → ℝ) : Continuous (ridge v) :=
  ridge_ct.comp (continuous_const.prodMk continuous_id)

theorem ridge_v (p : Dist S) : Continuous fun v => ridge v p :=
  ridge_ct.comp (continuous_id.prodMk continuous_const)

theorem probe_ct (μ : Trial S) : Continuous (probe μ) :=
  (av_reg μ).vary ridge_ct

theorem Regular.gain_ct (r : Regular L) : Continuous (gain L) :=
  r.vary (f := fun p v => ridge v p) (ridge_ct.comp continuous_swap)

theorem Regular.gain_av (r : Regular L) (μ : Trial S) :
    av μ (gain L) = L (probe μ) :=
  (r.flip (av_reg μ) ridge_ct).symm

theorem noJump_zero (r : Regular L) (p : Dist S) :
    noJump L 0 p = L (fun v => 1 - p.E v) := by
  simp only [noJump,zero_mul,dslope_same,Real.deriv_exp,exp_zero,mul_one,zero_smul,drift_zero,
    total_dist,deriv_mul_log one_ne_zero,log_one,zero_add,sumDrift r p]

theorem gain_score (r : Regular L) (p : Dist S) :
    gain L p = L (fun v => 1 - p.E v) + L (fun v => score ((p : S → ℝ) * v)) := by
  have he : Continuous (fun v : S → ℝ => p.E v) :=
    Dist.continuous_E continuous_const (fun i => continuous_apply i)
  have hc : Continuous (fun v : S → ℝ => score ((p : S → ℝ) * v)) :=
    score_ct.comp (continuous_const.mul continuous_id)
  rw [← r.add (f := fun v => 1-p.E v) (continuous_const.sub he) hc]
  unfold gain
  exact congrArg L (funext fun v => by
    change phi (p.E v) = 1 - p.E v + p.E v * log (p.E v)
    unfold phi
    ring)

/-- Exact continuous extension of the divergence per unit exposure. -/
def perTime (L : Rate S) (s : ℝ) (p : Dist S) :=
  exp (-mass (s • L)) * (noJump L s p + arrivals L score s ((p : S → ℝ) * drift (s • L)))

theorem Valid.perTime_ct (r : Valid L b) : Continuous (Function.uncurry (perTime L)) := by
  have hd : Continuous fun z : ℝ × Dist S => drift (z.1 • L) :=
    continuous_pi fun i => (continuous_fst.mul continuous_const).rexp
  have hm : Continuous fun z : ℝ × Dist S => mass (z.1 • L) :=
    continuous_fst.mul continuous_const
  exact hm.neg.rexp.mul ((noJump_ct L).add ((r.arrivals_ct growth_score).comp
    (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).mul hd))))

theorem Regular.perTime_zero (r : Regular L) : perTime L 0 = gain L := by
  ext p
  simp only [perTime,zero_smul,mass_zero,neg_zero,exp_zero,one_mul,noJump_zero r,
    drift_zero,mul_one,arrivals_zero,gain_score r]

theorem Valid.cost_scale (r : Valid L b) (p : Dist S) {s : ℝ} (hs : 0 ≤ s) :
    cost p (s • L) = s * perTime L s p := by
  rw [cost,cloud_eq,observe,r.evolve_scale growth_score hs,noJump_factor,perTime]
  ring

theorem Valid.cost_increment (r : Valid L b) (k : Valid K a) (p : Dist S)
    {s : ℝ} (hs : 0 ≤ s) :
    cost p (L + s • K) = cost p L + s * av (update p L) (perTime K s) := by
  rw [r.cost_rate (k.scale hs),← av_left]
  exact congrArg (cost p L + ·) (congrArg (av (update p L)) (funext fun q => k.cost_scale q hs))

theorem Valid.increment_ct (k : Valid K a) {Z : Type} [TopologicalSpace Z]
    {G : Z → Rate S} (h : Varies G) (r : ∀ z, Valid (G z) b)
    {p : Z → Dist S} (hp : Continuous p) {s : Z → ℝ} (hs : Continuous s) :
    Continuous fun z => av (update (p z) (G z)) (perTime K (s z)) :=
  av_vary (Varies.update_ct @h r hp)
    (k.perTime_ct.comp ((hs.comp continuous_fst).prodMk continuous_snd))

end
end Selection

