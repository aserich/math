module
public import Selection.Smooth

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L : Rate Q} {R : Rate (Config Q n)}
variable {q : Dist (Config Q n)} {ρ : Trial (Config Q n)} {v : Q → ℝ}
variable {K : Rate Q} {N m d : ℕ} {h δ s : ℝ}

theorem av_jensen_sq {S : Type} [Fintype S] (μ : Trial S)
    {f : Dist S → ℝ} (hf : Continuous f) : (av μ f)^2 ≤ av μ (fun x => f x ^ 2) := by
  let c := av μ f
  have he := (av_mean μ).pos (f := fun x => (f x - c)^2)
    ((hf.sub continuous_const).pow 2) fun _ _ => sq_nonneg _
  rw [show (fun x => (f x - c)^2) = fun x => f x^2 - 2*c*f x + c^2 from
    funext fun _ => by ring,av_add μ (f := fun x => f x ^ 2 - 2*c*f x) ((hf.pow 2).sub (continuous_const.mul hf)) continuous_const,
    av_sub μ (f := fun x => f x ^ 2) (g := fun x => 2*c*f x) (hf.pow 2) (continuous_const.mul hf),av_const,av_left] at he
  unfold c at he
  linarith

def depError (Q : Type) [Fintype Q] (h : ℝ) (n : ℕ) := √(pinBound Q h / n)

theorem depError_nn (Q : Type) [Fintype Q] (h : ℝ) (n : ℕ) :
    0 ≤ depError Q h n := sqrt_nonneg _

theorem depError_small (Q : Type) [Fintype Q] (h : ℝ) :
    Tendsto (depError Q h) atTop (𝓝 0) := by
  simpa only [Real.sqrt_zero] using!
    (tendsto_const_nhds (x := pinBound Q h) |>.div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))).sqrt

abbrev uni (n : ℕ) [NeZero n] := Dist.uniform (Fin n)
abbrev tuples (n : ℕ) [NeZero n] (d : ℕ) := Dist.uniform (Fin d → Fin n)

variable [NeZero n]

def WeakDep (ρ : Trial (Config Q n)) (δ : ℝ) :=
  ∀ (f : Config Q n → ℝ), (∀ z, |f z| ≤ 1) → ∀ c : Q,
    (uni n).E (fun i => av ρ fun q => |covariance q f (indicator i c)|) ≤ δ

theorem smooth_dep [NeZero N] (r : Valid R b) (l : Valid K b) (hb : 2 ≤ b)
    (hh : 0 < h) (hn : n ≤ N) (q : Dist (Config Q n)) :
    WeakDep (smooth q R K N h) (depError Q h n) := by
  intro f hf c
  let ρ := smooth q R K N h
  let g (i : Fin n) (x : Dist (Config Q n)) := covariance x f (indicator i c)
  have hc (i) : Continuous (g i) := cov_ct _ _
  have hx (i) : (av ρ fun x => |g i x|)^2 ≤ av ρ fun x => g i x ^ 2 := by
    simpa only [sq_abs] using av_jensen_sq ρ (hc i).abs
  apply Real.le_sqrt_of_sq_le
  refine ((uni n).jensen_sq _).trans (((uni n).mono hx).trans ?_)
  rw [Dist.uniform_E,Fintype.card_fin]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have he := pin_budget r l hb hh hn q hf c
  unfold varList at he
  rw [(av_reg ρ).sum univ (f := fun i x => g i x ^ 2) (fun i _ => (hc i).pow _)] at he
  exact he

theorem tuples_succ (n : ℕ) [NeZero n] (d : ℕ) (f : (Fin (d+1) → Fin n) → ℝ) :
    (tuples n (d+1)).E f = (uni n).E (fun i => (tuples n d).E fun w => f (Fin.cons i w)) := by
  simp only [tuples,uni,← batch_uniform,batch]

end
end Selection

