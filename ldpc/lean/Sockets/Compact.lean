module
public import Sockets.Population

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {X Y I : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : X → ℝ} {a b ε : ℝ} {E : Eval X}

/-- Probability of the high-error set is controlled by a finite collection
    of nonnegative continuous tests. Compactness makes the tolerance uniform. -/
theorem control [CompactSpace X] (hg : Continuous g) (P : (X → ℝ) → Prop)
    (h : ∀ x, 0 < g x → ∃ f, P f ∧ Continuous f ∧ (∀ y, 0 ≤ f y) ∧ 0 < f x)
    (he : 0 < ε) : ∃ δ > 0, ∀ E : Eval X, Mean E → (∀ f, P f → E f ≤ δ) → E g ≤ ε := by
  let G := fun x => g x - ε/2
  let Q := fun f : X → ℝ => Continuous f ∧ ∃ c ≥ (0:ℝ),
    ∀ E : Eval X, Mean E → ∀ u > (0:ℝ), (∀ v, P v → E v ≤ u) → E f ≤ c*u
  have hz : Q (fun _ => 0) := ⟨continuous_const,0,le_rfl,fun _ r _ _ _ =>
    by rw [r.const,zero_mul]⟩
  have ha (l r) (hl : Q l) (hr : Q r) : Q (fun x => l x + r x) := by
    obtain ⟨hu,c,hc,h⟩ := hl
    obtain ⟨hv,d,hd,i⟩ := hr
    refine ⟨hu.add hv,c+d,add_nonneg hc hd,fun e w u hp hh => ?_⟩
    rw [w.add hu hv,add_mul]
    exact add_le_add (h e w u hp hh) (i e w u hp hh)
  have hc : Continuous G := hg.sub continuous_const
  have hu (x) (hx : 0 ≤ G x) : ∃ f : X → ℝ,
      Continuous f ∧ (∀ y, 0 ≤ f y) ∧ Q f ∧ G x < f x := by
    obtain ⟨f,hp,hf,hn,hx'⟩ := h x (by unfold G at hx;linarith)
    let c := (G x+1)/f x
    have hc : 0 < c := div_pos (by linarith) hx'
    have hct : Continuous fun y => c*f y := continuous_const.mul hf
    refine ⟨_,hct,fun y => mul_nonneg hc.le (hn y),⟨hct,c,hc.le,?_⟩,?_⟩
    · intro e r u _ hd
      rw [r.left _ hf]
      exact mul_le_mul_of_nonneg_left (hd f hp) hc.le
    rw [show c*f x = G x+1 from div_mul_cancel₀ _ hx'.ne']
    exact lt_add_one _
  obtain ⟨f,⟨hf,c,hc',hn⟩,hm⟩ := compact_majorant hc Q hz ha hu
  let d := (ε/2)/(c+1)
  have hd : 0 < d := by unfold d;positivity
  refine ⟨d,hd,fun E r hE => ?_⟩
  have hl := (r.mono hc hf hm).trans (hn E r d hd hE)
  unfold G at hl
  rw [r.sub hg continuous_const,r.const] at hl
  have hw : (c+1)*d = ε/2 := mul_div_cancel₀ _ (by positivity)
  linarith

theorem finite_mean [Fintype I] (p : Dist I) {U : I → Eval X}
    (h : ∀ i, Mean (U i)) : Mean (fun f => p.E fun i => U i f) := by
  have he : (fun f => p.E fun i => U i f) = ∑ i, p i • U i := by
    funext f
    simp only [Dist.E,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  constructor
  · rw [he]
    exact reg_sum univ fun i _ => (h i).scale _
  · intro f hf hv
    exact p.nonneg fun i => (h i).pos hf hv
  change p.E (fun i => mass (U i)) = _
  simp [fun i => (h i).unit]

theorem grid_mean_of (N : ℕ) [NeZero N] {U : ℕ → Eval X}
    (h : ∀ i, Mean (U i)) : Mean (fun f => grid N fun i => U i f) := by
  have he : (fun f => grid N fun i => U i f) =
      fun f => (uni N).E fun i => U i f := funext fun _ => grid_fin _ _
  rw [he]
  exact finite_mean _ (U := fun i : Fin N => U i) fun i => h i

theorem mean_abs (r : Mean E) (hf : Continuous f) : |E f| ≤ E (fun x => |f x|) := by
  rw [abs_le]
  have hl := r.mono hf.abs.neg hf fun x => neg_abs_le (f x)
  have he : E (fun x => -|f x|) = -E (fun x => |f x|) := by
    simpa only [neg_one_mul] using r.left (-1) hf.abs
  exact ⟨he.symm.trans_le hl,r.mono hf hf.abs fun x => le_abs_self _⟩
end
end Sockets

