module
public import Selection.XorPositive
public import Selection.XorContraction

@[expose] public section
namespace Selection.Xor
open Real Finset MeasureTheory Filter Topology
noncomputable section

/-- An actual posterior law of the right barycenter has strictly higher
    unrestricted score than the limiting divergence, even for positive rates.
    Here J is the off-fixed-point likelihood functional, not a substitution
    of a trial law into an identity that holds only at a fixed point. -/
theorem counterexample {a t : ℝ} (ha : a ∈ Set.Ioc (0:ℝ) 1) (ht : 0 < t) (hs : 2*t < 1) :
    (∀ z, W a z ∈ Set.Icc (1-a) (1+a)) ∧
    (∀ c, Statement.mean trial (fun p => p c) = prior c) ∧
    0 < Statement.J prior (W a) t trial ∧
    Tendsto (Statement.graph prior (W a) t) atTop (𝓝 0) := by
  refine ⟨fun z => ?_,admissible,?_,?_⟩
  · unfold W
    split <;> constructor <;> linarith [ha.1]
  · unfold Statement.J Statement.inbox Statement.poisson
    simp only [Statement.draws_eq]
    exact trial_positive ha ht
  unfold Statement.graph Statement.poisson
  simp only [Statement.draws_eq]
  exact limit_zero ⟨ha.1.le,ha.2⟩ ht.le hs

theorem bit_information : truth prior (W 1) = log 2 := by
  change multi (fun z => phi (W 1 z)) (fun _ => prior) = _
  rw [pair_formula]
  simp only [uniform_E]
  norm_num [phi,W]
  ring

/-- Per-vertex uncertainty in nats for the noiseless ordered test. -/
theorem exact_entropy {t : ℝ} (ht : 0 ≤ t) (hs : 2*t < 1) :
    Tendsto (Statement.conditional prior (W 1) t) atTop (𝓝 ((2-t) * log 2)) := by
  have ha : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hw : 0 ≤ W 1 := fun z => (bounded ha z).1
  have he : entropy prior = 2 * log 2 := by
    rw [entropy]
    simp only [fair,Dist.const,one_div,log_inv,neg_neg]
    rw [show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
    ring
  have h := ((tendsto_const_nhds (x := entropy prior)).sub
    (known_limit prior hw t)).add (limit_zero ha ht hs)
  rw [bit_information,add_zero] at h
  rw [sub_mul,← he]
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  let : NeZero n := ⟨hn.ne'⟩
  rw [Statement.conditional_eq prior hw ht,graph_entropy_eq prior hw ht]

end
end Selection.Xor

