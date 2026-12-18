module
public import Selection.Semigroup

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S : Type} {u v : S → ℝ} {L K : Rate S} {a b c : ℝ} {f g : (S → ℝ) → ℝ}

def drift (L : Rate S) : S → ℝ := fun i => exp (L fun v => 1 - v i)

/-- Reference expectation after one Poisson experiment, allowing arbitrary
    initial weights. This includes both no-event and event factors. -/
def observe (L : Rate S) (f : (S → ℝ) → ℝ) (u : S → ℝ) :=
  exp (-mass L) * evolve L f (u * drift L)

theorem drift_pos (L : Rate S) (i : S) : 0 < drift L i := exp_pos _
theorem drift_nn (L : Rate S) : 0 ≤ drift L := fun i => (drift_pos L i).le

@[simp] theorem drift_zero : drift (0 : Rate S) = 1 := by
  ext i
  simp [drift]

theorem drift_add (L K : Rate S) : drift (L+K) = drift L * drift K := by
  ext i
  simp only [drift,Pi.add_apply,Pi.mul_apply,Real.exp_add]

theorem Regular.drift_eq (r : Regular L) (i : S) :
    drift L i = exp (mass L - L (fun v => v i)) := by
  rw [drift, r.sub continuous_const (continuous_apply i)]
  rfl

theorem Varies.drift_ct {Z : Type} [TopologicalSpace Z] {G : Z → Rate S}
    (r : Varies G) : Continuous fun z => drift (G z) :=
  continuous_pi fun i => (Varies.ct @r (continuous_const.sub (continuous_apply i))).rexp

@[simp] theorem evolve_zero (f : (S → ℝ) → ℝ) (u : S → ℝ) :
    evolve 0 f u = f u := by
  rw [evolve,tsum_eq_single 0]
  · simp [series]
  rintro (_|n) hn
  · exact (hn rfl).elim
  simp [series,steps_succ]

@[simp] theorem observe_zero (f : (S → ℝ) → ℝ) (u : S → ℝ) :
    observe 0 f u = f u := by simp [observe]

theorem observe_translated (L : Rate S) (f : (S → ℝ) → ℝ) (u v : S → ℝ) :
    observe L f (u * v) = observe L (fun w => f (w * v)) u := by
  rw [observe,observe,mul_right_comm u v (drift L),evolve_translated L f _ v]

theorem Regular.observe_left (r : Regular L) (hf : Continuous f) (x : ℝ) (u : S → ℝ) :
    observe L (fun v => x * f v) u = x * observe L f u := by
  rw [observe,observe,r.evolve_left hf,mul_left_comm]

theorem Regular.observe_probe (r : Regular L) (u : S → ℝ) (i : S) :
    observe L (fun v => v i) u = u i := by
  rw [observe,r.evolve_probe,Pi.mul_apply,r.drift_eq,mul_assoc,← exp_add,sub_add_cancel,
    mul_left_comm,← exp_add,neg_add_cancel,exp_zero,mul_one]

theorem Regular.observe_const (r : Regular L) (u : S → ℝ) (c : ℝ) :
    observe L (fun _ => c) u = c := by
  have hh : evolve L (fun _ => c) (u * drift L) = c * exp (mass L) := by
    rw [evolve,← (exp_series (mass L)).tsum_eq,← tsum_mul_left]
    exact tsum_congr fun n => by rw [series,steps,r.batch_const,mul_div_assoc]
  rw [observe,hh,mul_left_comm,← exp_add,neg_add_cancel,exp_zero,mul_one]

variable [Fintype S]

theorem cloud_eq (p : Dist S) (L : Rate S) (f : (S → ℝ) → ℝ) :
    cloud p L f = observe L f p := rfl

theorem Varies.observe_ct {Z : Type} [TopologicalSpace Z] {G : Z → Rate S}
    (r : Varies G) (s : ∀ z, Valid (G z) b) {p : Z → S → ℝ} (hp : Continuous p)
    (hf : Growth f) : Continuous fun z => observe (G z) f (p z) :=
  (Varies.ct @r (continuous_const (y := (1:ℝ)))).neg.rexp.mul
    (Varies.evolve_ct @r s (hp.mul (Varies.drift_ct @r)) hf)

theorem Valid.observe_growth (r : Valid L b) (hf : Growth f) : Growth (observe L f) :=
  ((r.evolve_growth hf).translated (drift L)).left (exp (-mass L))

theorem Valid.observe_rate (r : Valid L b) (s : Valid K a) (hf : Growth f)
    (u : S → ℝ) : observe (L+K) f u = observe L (observe K f) u := by
  rw [observe,mass_add,neg_add,exp_add,drift_add,← mul_assoc u,
    r.evolve_add_rate s hf,evolve_translated L (evolve K f) _ (drift K)]
  conv_rhs => rw [observe]
  rw [mul_assoc]
  exact congrArg (exp (-mass L) * ·)
    (r.evolve_left ((s.evolve_growth hf).translated (drift K)).ct _ _).symm

theorem Valid.observe_add (r : Valid L b) (hf : Growth f) (hg : Growth g)
    (u : S → ℝ) :
    observe L (fun v => f v + g v) u = observe L f u + observe L g u := by
  rw [observe,observe,observe,r.evolve_add hf hg,mul_add]

theorem Valid.observe_sub (r : Valid L b) (hf : Growth f) (hg : Growth g)
    (u : S → ℝ) :
    observe L (fun v => f v - g v) u = observe L f u - observe L g u := by
  simpa only [neg_one_mul,sub_eq_add_neg] using (r.observe_add hf (hg.left (-1)) u).trans
    (congrArg (observe L f u + ·) (r.observe_left hg.ct _ _))

theorem Valid.observe_le (r : Valid L b) (hf : Growth f) (hg : Growth g)
    (hu : 0 ≤ u) (h : ∀ v, 0 ≤ v → f v ≤ g v) :
    observe L f u ≤ observe L g u :=
  mul_le_mul_of_nonneg_left (r.evolve_le hf hg (mul_nonneg hu (drift_nn _)) h) (exp_pos _).le

theorem Valid.observe_eq (r : Valid L b) (hf : Growth f) (hg : Growth g)
    (hu : 0 ≤ u) (h : ∀ v, 0 ≤ v → f v = g v) :
    observe L f u = observe L g u :=
  congrArg _ (r.evolve_eq hf hg (mul_nonneg hu (drift_nn _)) h)

theorem Valid.observe_sum {I : Type*} (r : Valid L b) (u : S → ℝ)
    (s : Finset I) {h : I → (S → ℝ) → ℝ} (a : ∀ i ∈ s, Growth (h i)) :
    observe L (fun v => ∑ i ∈ s, h i v) u = ∑ i ∈ s, observe L (h i) u := by
  classical
  suffices d : Growth (fun v => ∑ i ∈ s, h i v) ∧
      observe L (fun v => ∑ i ∈ s, h i v) u = ∑ i ∈ s, observe L (h i) u from d.2
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using And.intro (growth_const (S := S) 0) (r.observe_const u 0)
  | @insert i s hi ih =>
    obtain ⟨hg,he⟩ := ih (fun _ hj => a _ (mem_insert_of_mem hj))
    have ht := a i (mem_insert_self _ _)
    simp only [sum_insert hi,r.observe_add ht hg,he]
    exact ⟨ht.add hg,trivial⟩

theorem Valid.observe_total (r : Valid L b) (u : S → ℝ) :
    observe L total u = total u := by
  unfold total
  rw [r.observe_sum _ univ (h := fun i v => v i) fun i _ => growth_coord i]
  simp only [r.observe_probe]

end
end Selection

