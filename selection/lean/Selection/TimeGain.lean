module
public import Selection.SampleError

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L : Rate Q} {R : Rate (Config Q n)}
variable {q : Dist (Config Q n)} {ρ : Trial (Config Q n)} {v : Q → ℝ}
variable {K : Rate Q} {N m d : ℕ} {h δ s : ℝ}

structure Window (W : (Fin k → Q) → ℝ) (a b : ℝ) : Prop where
  pos : 0 < a
  low : a ≤ 1
  high : 2 ≤ b
  mem : ∀ z, W z ∈ Set.Icc a b


section
omit [Fintype Q]

theorem Window.left (H : Window W a b) : a ∈ Set.Icc (0:ℝ) 1 := ⟨H.pos.le,H.low⟩
theorem Window.one (H : Window W a b) : 1 ≤ b := le_trans (by norm_num) H.high
theorem Window.bpos (H : Window W a b) : 0 < b := zero_lt_one.trans_le H.one
theorem Window.bound (H : Window W a b) (z) : W z ∈ Set.Icc 0 b :=
  ⟨H.pos.le.trans (H.mem z).1,(H.mem z).2⟩
theorem Window.abs (H : Window W a b) (z) : |W z| ≤ b := by
  rw [abs_of_nonneg (H.bound z).1]
  exact (H.bound z).2

end

def timeError (Q : Type) [Fintype Q] (k : ℕ) (a b δ : ℝ) :=
  logJump a b * b * factorError Q k δ

theorem small_timeError (Q : Type) [Fintype Q] (k : ℕ) (a b h : ℝ) :
    Tendsto (fun n => timeError Q k a b (depError Q h n)) atTop (𝓝 0) := by
  simpa only [mul_zero] using! (small_factor Q k h).const_mul (logJump a b*b)

theorem Window.phi_sample (H : Window W a b) (q : Dist (Config Q n)) (w : Fin k → Fin n) :
    |phi (q.E (tupleTest W w)) - phi (multi W (marg q ∘ w))| ≤
      logJump a b * b * jointErr w q := by
  refine (phi_lip H.pos (q.bounds fun z => H.mem (z ∘ w)) (multi_bounds H.mem _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (jointErr_bound q w H.abs) (logJump_nn a b)

variable [NeZero n]

theorem Window.time_bound (H : Window W a b) (q : Dist (Config Q n)) :
    energy W (empirical q) ≤ gain (graphUnit W) q +
      logJump a b * b * (tuples n k).E (fun w => jointErr w q) := by
  rw [energy_empirical,gain,graphUnit,draw,← Dist.left,← Dist.add]
  apply Dist.mono
  intro w
  exact sub_le_iff_le_add'.mp (by
    exact (le_abs_self _).trans ((abs_sub_comm _ _).trans_le (H.phi_sample q w)))

theorem WeakDep.time (h : WeakDep ρ δ) (H : Window W a b) :
    av ρ (fun q => energy W (empirical q)) ≤
      av ρ (gain (graphUnit W)) + timeError Q k a b δ := by
  have hc : Continuous (gain (graphUnit (V := Fin n) W)) :=
    (graphUnit_valid H.one H.bound).gain_ct
  have hd : Continuous fun q : Dist (Config Q n) =>
      logJump a b * b * (tuples n k).E (fun w => jointErr w q) :=
    continuous_const.mul (average_jointErr_ct k)
  refine (av_mono ρ (energy_ct continuous_const empirical_ct) (hc.add hd)
    H.time_bound).trans ?_
  change av ρ (fun q => gain (graphUnit W) q +
    logJump a b * b * (tuples n k).E (fun w => jointErr w q)) ≤ _
  rw [av_add ρ hc hd,av_left]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.average_factor _)
    (mul_nonneg (logJump_nn a b) H.bpos.le))

theorem av_gain_graph (ρ : Trial (Config Q n)) (W : (Fin k → Q) → ℝ) (t : ℝ) :
    av ρ (gain (graphRate W t)) = ((n:ℝ)*t) * av ρ (gain (graphUnit W)) := by
  rw [graph_eq,Fintype.card_fin,← av_left]
  rfl

end
end Selection

