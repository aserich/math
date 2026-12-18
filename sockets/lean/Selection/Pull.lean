module
public import Selection.Uniform

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {X Y : Type} {L K : Rate Y} {a b : ℝ}

def pull (L : Rate Y) (α : X → Y) : Rate X := push L fun v => v ∘ α

theorem Valid.pull (r : Valid L b) (α : X → Y) : Valid (Selection.pull L α) b := by
  have hc : Continuous fun v : Y → ℝ => v ∘ α := continuous_pi fun _ => continuous_apply _
  exact ⟨r.push_map hc,r.ge,Supports.push_map r.supp hc fun _ hv i => hv (α i)⟩

theorem pull_apply (L : Rate Y) (α : X → Y) (f : (X → ℝ) → ℝ) :
    pull L α f = L fun v => f (v ∘ α) := rfl
@[simp] theorem pull_mass (L : Rate Y) (α : X → Y) : mass (pull L α) = mass L := rfl
@[simp] theorem pull_add (L K : Rate Y) (α : X → Y) :
    pull (L + K) α = pull L α + pull K α := rfl

theorem Valid.pull_eq (r : Valid L b) (α : X → Y) (x : X → ℝ) (y : Y → ℝ)
    {f : (X → ℝ) → ℝ} {g : (Y → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ v : Y → ℝ, 0 ≤ v → f (x * (v ∘ α)) = g (y * v)) :
    observe (Selection.pull L α) f x = observe L g y := by
  rw [observe,observe,pull_mass]
  unfold evolve series
  refine congrArg (_ * ·) (tsum_congr fun d : ℕ => congrArg (· / (d.factorial:ℝ)) ?_)
  rw [steps,Selection.pull,batch_push,steps]
  have hc : Continuous fun w : Fin d → Y → ℝ => word ((fun v => v ∘ α) ∘ w) :=
    (word_ct d).comp (continuous_pi fun j =>
      continuous_pi fun i => (continuous_apply (α i)).comp (continuous_apply j))
  refine Supports.eq (Supports.batch_s r.supp r.toRegular d) (r.batch_reg d).toRules
    (hf.comp (continuous_const.mul hc)) (hg.comp (continuous_const.mul (word_ct d))) ?_
  intro w hw
  change f (x * drift (Selection.pull L α) * word ((fun v => v ∘ α) ∘ w)) =
    g (y * drift L * word w)
  rw [mul_assoc,mul_assoc]
  exact he (drift L * word w) (mul_nonneg (drift_nn _) (box_nn (word_box hw)))

variable [Fintype X] [Fintype Y]

theorem Valid.pull_cost (r : Valid L b) (α : X → Y) (p : Dist X) :
    cost p (Selection.pull L α) = cost (p.image α) L := by
  apply r.pull_eq α p (p.image α) score_ct score_ct
  intro v _
  have he : total ((p : X → ℝ) * (v ∘ α)) = total (((p.image α) : Y → ℝ) * v) :=
    (p.image_E α v).symm
  rw [score,score,he]

theorem post_E (p : Dist X) {u : X → ℝ} (hu : 0 ≤ u) (f : X → ℝ) :
    total u * (posterior p u).E f = ∑ i, u i * f i := by
  rw [Dist.E,mul_sum]
  exact sum_congr rfl fun i _ => by rw [← mul_assoc,post_mul p hu]

theorem post_E_mul (p : Dist X) {u : X → ℝ} (hu : 0 ≤ u) (f : X → ℝ) :
    p.E u * (posterior p ((p : X → ℝ) * u)).E f = p.E (fun i => u i * f i) := by
  change total ((p : X → ℝ) * u) * _ = _
  rw [post_E p (mul_nonneg p.nn hu)]
  exact sum_congr rfl fun i _ => mul_assoc _ _ _

theorem weighted_image (α : X → Y) (p : Dist X) (f : Dist Y → ℝ)
    {u : X → ℝ} (hu : 0 ≤ u) :
    weighted p (fun q => f (q.image α)) ((p : X → ℝ) * u) =
      p.E u * f ((posterior p ((p : X → ℝ) * u)).image α) :=
  weighted_eq _ _ (mul_nonneg p.nn hu)

end
end Selection

