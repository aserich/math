module
public import Selection.Tilt

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S : Type} {u v : S → ℝ} {L K : Rate S} {a b c : ℝ} {f g : (S → ℝ) → ℝ}

structure Same {X : Type} [TopologicalSpace X] (E F : Eval X) : Prop where
  test : ∀ f : X → ℝ, Continuous f → E f = F f

theorem Same.refl {X : Type} [TopologicalSpace X] (E : Eval X) : Same E E :=
  ⟨fun _ _ => rfl⟩

theorem Same.symm {X : Type} [TopologicalSpace X] {E F : Eval X} (h : Same E F) :
    Same F E := ⟨fun _ k => (h.test _ k).symm⟩

theorem Same.steps_eq (h : Same L K) (r : Regular L) (hf : Continuous f)
    (u : S → ℝ) (n : ℕ) : steps L n f u = steps K n f u := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    rw [steps_succ,steps_succ,h.test (fun v => steps L n f (u*v)) ((r.steps_ct n hf).comp (continuous_const.mul continuous_id))]
    exact congrArg K (funext fun _ => ih _)

theorem Same.raw_eq (h : Same L K) (r : Regular L) (hf : Continuous f) (u : S → ℝ) :
    raw L f u = raw K f u := by
  have he : mass L = mass K := h.test _ continuous_const
  rw [raw,raw,he]
  exact congrArg _ (tsum_congr fun _ => by rw [series,series,h.steps_eq r hf])

theorem Same.observe_eq (h : Same L K) (r : Regular L) (hf : Continuous f)
    (u : S → ℝ) : observe L f u = observe K f u := by
  have hh : drift L = drift K := funext fun i =>
    congrArg exp (h.test _ (continuous_const.sub (continuous_apply i)))
  rw [observe_raw,observe_raw,hh,h.raw_eq r hf]

theorem Regular.steps_tilt (r : Regular L) (i : S) (hf : Continuous f)
    (u : S → ℝ) (n : ℕ) :
    steps L n (fun v => v i * f v) u = u i * steps (Selection.tilt L (fun v => v i)) n f u := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    rw [steps_succ,steps_succ]
    let T := Selection.tilt L (fun v => v i)
    have ht := r.tilt (continuous_apply i)
    have hc : Continuous (fun v => v i * steps T n f (u*v)) :=
      (continuous_apply i).mul ((ht.steps_ct n hf).comp (continuous_const.mul continuous_id))
    change _ = u i * L (fun v => v i * steps T n f (u*v))
    rw [← r.left _ hc]
    exact congrArg L (funext fun v => by rw [ih,Pi.mul_apply,mul_assoc])

theorem Regular.observe_tilt (r : Regular L) (i : S) (hf : Continuous f) (u : S → ℝ) :
    observe L (fun v => v i * f v) u =
      u i * raw (Selection.tilt L (fun v => v i)) (fun w => f (w*u)) (drift L) := by
  let T := Selection.tilt L (fun v => v i)
  have he (z : S → ℝ) : evolve L (fun v => v i * f v) z = z i * evolve T f z := by
    rw [evolve,evolve,← tsum_mul_left]
    exact tsum_congr fun n => by rw [series,series,r.steps_tilt i hf,mul_div_assoc]
  rw [observe,he,← raw_translated,mul_comm (drift L) u,raw,Pi.mul_apply,r.drift_eq,tilt_mass]
  have hx : exp (-mass L) * exp (mass L - L (fun v => v i)) = exp (-L (fun v => v i)) := by
    rw [← exp_add]
    congr 1
    ring
  change _ = u i * (exp (-L (fun v => v i)) * evolve T f (u*drift L))
  rw [← hx]
  ring

variable [Fintype S]

theorem BTest.times_growth (hf : BTest f) (hg : Growth g) :
    Growth (fun v => g v * f v) := by
  obtain ⟨C,hC,hc⟩ := hf.bounded
  obtain ⟨D,hD,hd⟩ := hg.quad
  refine ⟨hg.ct.mul hf.ct,D*C,mul_nonneg hD hC,?_⟩
  intro U hu v hv
  rw [abs_mul]
  exact (mul_le_mul (hd hu hv) (hc v) (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem Valid.observe_mixture (r : Valid L b) (p : Dist S) (hf : BTest f) :
    observe L (fun v => total v * f v) p = p.E fun i =>
      raw (tilt L (fun v => v i)) (fun w => f (w * (p : S → ℝ))) (drift L) := by
  have he : (fun v => total v * f v) = (fun v => ∑ i, v i * f v) :=
    funext fun _ => Finset.sum_mul _ _ _
  rw [he,r.observe_sum _ univ (h := fun i v => v i * f v)
    (fun i _ => hf.times_growth (growth_coord i))]
  exact sum_congr rfl fun i _ => r.observe_tilt i hf.ct _

theorem E_vector_ct (p : Dist S) : Continuous p.E :=
  Dist.continuous_E continuous_const fun i => continuous_apply i

theorem Valid.conditional (r : Valid L b) (p : Dist S) {F : ℝ → ℝ} (h : BTest F) :
    observe L (fun v => total v * F (total v)) p = p.E fun i =>
      raw (tilt L (fun v => v i)) (fun w => F (p.E w)) (drift L) := by
  rw [r.observe_mixture p (h.comp total_ct)]
  exact p.eq fun i => congrArg (fun G => raw (tilt L (fun v => v i)) G (drift L))
    (funext fun w => by rw [mul_comm w]; rfl)

end
end Selection

