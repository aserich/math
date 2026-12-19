module
public import Occupy.PoissonProduct

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {A X : Type} {W : A → Type} {l : Filter A}
variable {p : X → ℝ} {S : ∀ a, Finset (W a)} {T : ∀ a, W a → X}
variable {f g : X → ℝ} {b : ℝ}

def Pass (l : Filter A) (S : ∀ a, Finset (W a)) (T : ∀ a, W a → X)
    (p f : X → ℝ) :=
  ∃ z, HasSum (fun x => p x * f x) z ∧
    Tendsto (fun a => av (S a) (fun w => f (T a w))) l (𝓝 z)

theorem Pass.limit (h : Pass l S T p f) :
    Tendsto (fun a => av (S a) (fun w => f (T a w))) l (𝓝 (∑' x, p x * f x)) := by
  obtain ⟨y,h,g⟩ := h
  rwa [h.tsum_eq]

theorem Pass.sub (h : Pass l S T p f) (g' : Pass l S T p g) :
    Pass l S T p (fun x => f x - g x) := by
  obtain ⟨x,hx,h⟩ := h
  obtain ⟨y,hy,g⟩ := g'
  exact ⟨x-y,(hx.sub hy).congr_fun fun i => mul_sub _ _ _,
    (h.sub g).congr fun a => (av_sub _ _ _).symm⟩

theorem Pass.scale (h : Pass l S T p f) (c : ℝ) :
    Pass l S T p (fun x => f x * c) := by
  obtain ⟨y,hy,h⟩ := h
  exact ⟨y*c,(hy.mul_right c).congr_fun fun _ => (mul_assoc _ _ _).symm,
    (h.mul_const c).congr fun a => (av_mul _ _ _).symm⟩

theorem Pass.sum {I : Type} (R : Finset I) (G : I → X → ℝ)
    (h : ∀ i ∈ R, Pass l S T p (G i)) :
    Pass l S T p (fun x => ∑ i ∈ R, G i x) := by
  refine ⟨∑ i ∈ R, ∑' x, p x * G i x,?_,?_⟩
  · simp only [mul_sum]
    refine hasSum_sum (f:=fun i x => p x * G i x) ?_
    intro i hi
    obtain ⟨y,hy,_⟩ := h i hi
    exact hy.summable.hasSum
  · simp only [av_sum]
    exact tendsto_finsetSum _ (fun i hi => (h i hi).limit)

theorem Pass.approx (hp : ∀ x, 0 ≤ p x) (h1 : HasSum p 1) (hf : ∀ x, |f x| ≤ b)
    (ap : ∀ ε : ℝ, 0 < ε → ∃ g r : X → ℝ, Pass l S T p g ∧ Pass l S T p r ∧
      (∑' x, p x * r x) < ε ∧ ∀ x, |f x - g x| ≤ r x) :
    Pass l S T p f := by
  have hh : Summable (fun x => p x * f x) :=
    Summable.of_norm_bounded (h1.mul_right b).summable fun i => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hp i)]
      exact mul_le_mul_of_nonneg_left (hf i) (hp i)
  refine ⟨_,hh.hasSum,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨g,R,⟨y,hy,gy⟩,⟨z,hz,gz⟩,hz',h⟩ := ap (ε/4) (by linarith)
  rw [hz.tsum_eq] at hz'
  have hu := hasSum_le (fun i => (mul_le_mul_of_nonneg_left
    (sub_le_iff_le_add.mp (abs_le.mp (h i)).2) (hp i)).trans_eq (mul_add _ _ _))
      hh.hasSum (hz.add hy)
  have hl := hasSum_le (fun i => (mul_le_mul_of_nonneg_left
    (show g i ≤ R i + f i by linarith only [(abs_le.mp (h i)).1]) (hp i)).trans_eq (mul_add _ _ _)) hy (hz.add hh.hasSum)
  filter_upwards [Metric.tendsto_nhds.mp gy (ε/4) (by linarith),
    gz.eventually (gt_mem_nhds (show z < ε/2 by linarith))] with a ha hb
  have hm := av_mono (S:=S a) (f:=fun w => f (T a w)) (g:=fun w => R (T a w) + g (T a w))
    fun _ _ => sub_le_iff_le_add.mp (abs_le.mp (h _)).2
  have hn := av_mono (S:=S a) (f:=fun w => g (T a w)) (g:=fun w => R (T a w) + f (T a w))
    fun w _ => by linarith only [(abs_le.mp (h (T a w))).1]
  rw [av_add] at hm hn
  rw [Real.dist_eq,abs_lt] at ha ⊢
  constructor <;> linarith
end
end Occupy
