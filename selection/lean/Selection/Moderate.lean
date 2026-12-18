module
public import Selection.PairGram

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S X Y : Type} {L K : Rate S} {a b s C D B : ℝ} {f g : (S → ℝ) → ℝ}

variable [Fintype S] [Fintype X]

structure Moderate (f : (S → ℝ) → ℝ) : Prop where
  ct : Continuous f
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ v, |f v| ≤ C * vol v

theorem mod_coord (i : S) : Moderate fun v : S → ℝ => v i :=
  ⟨continuous_apply _,1,zero_le_one,by
    intro v
    rw [one_mul]
    exact single_le_sum (f := fun j => |v j|) (fun _ _ => abs_nonneg _) (mem_univ i)⟩

theorem Moderate.growth (h : Moderate f) : Growth f := by
  obtain ⟨c,hc,he⟩ := h.bound
  refine ⟨h.ct,c,hc,fun hU v hv => (he v).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (hv.trans (by nlinarith)) hc

theorem Moderate.left (h : Moderate f) (s : ℝ) : Moderate fun v => s * f v := by
  obtain ⟨c,hc,he⟩ := h.bound
  refine ⟨continuous_const.mul h.ct,|s| * c,mul_nonneg (abs_nonneg _) hc,fun v => ?_⟩
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (he v) (abs_nonneg _)

theorem Moderate.abs (h : Moderate f) : Moderate fun v => |f v| := by
  obtain ⟨c,hc,he⟩ := h.bound
  exact ⟨h.ct.abs,c,hc,fun v => (abs_abs _).trans_le (he v)⟩

theorem Moderate.sub (h : Moderate f) (k : Moderate g) : Moderate fun v => f v - g v := by
  obtain ⟨c,hc,he⟩ := h.bound
  obtain ⟨d,hd,hf⟩ := k.bound
  refine ⟨h.ct.sub k.ct,c+d,add_nonneg hc hd,fun v => ?_⟩
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add (he v) (hf v))

theorem Moderate.add (h : Moderate f) (k : Moderate g) : Moderate fun v => f v + g v := by
  simpa only [neg_one_mul,sub_neg_eq_add] using h.sub (k.left (-1))

theorem Moderate.mul (h : Moderate f) (k : Moderate g) : Growth fun v => f v * g v := by
  obtain ⟨c,hc,he⟩ := h.bound
  obtain ⟨d,hd,hf⟩ := k.bound
  refine ⟨h.ct.mul k.ct,c*d,mul_nonneg hc hd,?_⟩
  intro U hU v hv
  rw [abs_mul,sq,mul_mul_mul_comm]
  exact mul_le_mul ((he v).trans (mul_le_mul_of_nonneg_left hv hc))
    ((hf v).trans (mul_le_mul_of_nonneg_left hv hd))
    (abs_nonneg _) (mul_nonneg hc (zero_le_one.trans hU))

theorem Moderate.sq (h : Moderate f) : Growth fun v => f v ^ 2 := by
  simpa only [pow_two] using h.mul h

theorem Moderate.sum {I : Type*} (s : Finset I) {F : I → (S → ℝ) → ℝ}
    (h : ∀ i ∈ s, Moderate (F i)) : Moderate fun v => ∑ i ∈ s, F i v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp; exact continuous_const,0,le_rfl,by simp⟩
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Moderate.average (p : Dist X) {F : X → (S → ℝ) → ℝ}
    (h : ∀ i, Moderate (F i)) : Moderate (fun v => p.E fun i => F i v) :=
  Moderate.sum univ (F := fun i v => p i * F i v) fun i _ => (h i).left _

theorem Growth.sum {I : Type*} (s : Finset I) {F : I → (S → ℝ) → ℝ}
    (h : ∀ i ∈ s, Growth (F i)) : Growth fun v => ∑ i ∈ s, F i v := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using growth_const (S := S) 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Growth.average (p : Dist X) {F : X → (S → ℝ) → ℝ}
    (h : ∀ i, Growth (F i)) : Growth (fun v => p.E fun i => F i v) :=
  Growth.sum univ (F := fun i v => p i * F i v) fun i _ => (h i).left _

theorem Valid.ref_add (r : Valid L b) (hf : Growth f) (hg : Growth g) :
    refMean L (fun v => f v + g v) = refMean L f + refMean L g :=
  r.observe_add hf hg _

theorem Valid.ref_sub (r : Valid L b) (hf : Growth f) (hg : Growth g) :
    refMean L (fun v => f v - g v) = refMean L f - refMean L g :=
  r.observe_sub hf hg _

omit [Fintype S] in
theorem Regular.ref_left (r : Regular L) (hf : Continuous f) (c : ℝ) :
    refMean L (fun v => c * f v) = c * refMean L f :=
  r.observe_left hf _ _

omit [Fintype S] in
theorem Regular.ref_const (r : Regular L) (c : ℝ) :
    refMean L (fun _ => c) = c := r.observe_const _ _

theorem Valid.ref_le (r : Valid L b) (hf : Growth f) (hg : Growth g)
    (h : ∀ v, 0 ≤ v → f v ≤ g v) : refMean L f ≤ refMean L g :=
  r.observe_le hf hg zero_le_one h

theorem Valid.ref_nn (r : Valid L b) (hf : Growth f) (h : ∀ v, 0 ≤ v → 0 ≤ f v) :
    0 ≤ refMean L f := (r.ref_const 0).symm.trans_le (r.ref_le (growth_const 0) hf h)

theorem Valid.ref_sum {I : Type*} (r : Valid L b) (s : Finset I) {F : I → (S → ℝ) → ℝ}
    (h : ∀ i ∈ s, Growth (F i)) :
    refMean L (fun v => ∑ i ∈ s, F i v) = ∑ i ∈ s, refMean L (F i) := r.observe_sum _ _ h

theorem Valid.ref_average (r : Valid L b) (p : Dist X) {F : X → (S → ℝ) → ℝ}
    (h : ∀ i, Growth (F i)) :
    refMean L (fun v => p.E (fun i => F i v)) = p.E fun i => refMean L (F i) := by
  unfold Dist.E
  rw [r.ref_sum univ (F := fun i v => p i * F i v) (fun i _ => (h i).left _)]
  exact sum_congr rfl fun i _ => r.ref_left (h i).ct _

end
end Selection

