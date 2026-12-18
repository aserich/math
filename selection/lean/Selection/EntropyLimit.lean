module
public import Selection.CloudEntropy
public import Selection.TensorEntropy
public import Selection.ObservedTuple
public import Selection.Nonnegative

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {k n : ℕ} {u : Fin k → Dist Q} {μ : Fin k → Trial Q}
  {W : (Fin k → Q) → ℝ} {a s t b : ℝ} {p : Dist Q} {ν : Trial Q}

/-- Expected uncertainty of the entire hidden vector, per vertex. -/
def graphEntropy (p : Dist Q) (W : Config Q k → ℝ) (t : ℝ) (n : ℕ) :=
  av (update (iid p n) (graphRate W t)) entropy / n

/-- At fixedness the posterior in the cavity and at the root have the same
    law. Only two entropies enter, with no reference measure or compensator. -/
def entropyValue (W : Config Q k → ℝ) (t : ℝ) (ν : Trial Q) :=
  av ν entropy - t * batch (av ν) k (dependence W)

def truth (p : Dist Q) (W : Config Q k → ℝ) := (iid p k).E (fun z => phi (W z))

theorem fixed_entropy (h : 0 ≤ W) (ht : 0 ≤ t) (hf : Fixed p W t ν) :
    entropyValue W t ν = entropy p - t * truth p W + bethe p W t ν := by
  obtain ⟨b,hb,hw⟩ := finite_cap W h
  have he := (fixed_iff hw hb ht).mp hf
  rw [response,zero_add] at he
  have hh := (messages_valid hb hw ht ν).cloud_entropy p
  rw [he] at hh
  have hd := tensor_dependence (μ := fun _ => ν) (u := fun _ => p) (fun _ => hf.1) h
  simp only [tensor_same] at hd
  let G := fun x j => batch (av ν) k fun q => phi (slice W q j x)
  have hc : known p (messages t W ν) = t * ∑ j : Fin k, p.E (fun x => G x j) := by
    change p.E (fun x => t * ∑ j, G x j) = _
    rw [p.left,p.sum univ G]
  change batch (av ν) k (dependence W) = truth p W + ((k:ℝ)-1) * energy W ν -
    ∑ j, p.E (fun x => G x j) at hd
  rw [entropyValue,hh,hc,hd,bethe]
  change _ = _ + (cost p (messages t W ν) - _)
  ring

theorem known_graph (p : Dist Q) (W : Config Q k → ℝ) (t : ℝ) (n : ℕ) [NeZero n] :
    known (iid p n) (graphRate W t) / n = t * tupleMean p n (fun z => phi (W z)) := by
  rw [known,graph_eq,Fintype.card_fin]
  change (iid p n).E (fun z => ((n:ℝ)*t) *
    (tuples n k).E (fun w => phi (W (z ∘ w)))) / n = _
  rw [Dist.left,mul_assoc,mul_div_cancel_left₀ _ (cast_pos n).ne']
  rfl

theorem known_limit (p : Dist Q) (h : 0 ≤ W) (t : ℝ) :
    Tendsto (fun n => known (iid p n) (graphRate W t) / n) atTop (𝓝 (t * truth p W)) := by
  obtain ⟨b,_,hw⟩ := finite_cap (fun z => phi (W z)) fun z => phi_nn (h z)
  have hc : Tendsto (fun n : ℕ => |t| * ((k:ℝ) * (k-1) / 2 * (b/n))) atTop (𝓝 0) := by
    simpa only [mul_zero] using!
      (((tendsto_const_nhds (x := b)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul
        ((k:ℝ)*(k-1)/2)).const_mul |t|
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hc
  filter_upwards [eventually_gt_atTop 0] with n hn
  let : NeZero n := ⟨hn.ne'⟩
  rw [known_graph,← mul_sub,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (tuple_error p n hw) (abs_nonneg _)

theorem graph_entropy_eq (p : Dist Q) (h : 0 ≤ W) (ht : 0 ≤ t) (n : ℕ) [NeZero n] :
    graphEntropy p W t n = entropy p - known (iid p n) (graphRate W t) / n + density p W t n := by
  obtain ⟨b,hb,hw⟩ := finite_cap W h
  have he : entropy (iid p n) = n * entropy p := by
    simpa using! entropy_joint (fun _ : Fin n => p)
  rw [graphEntropy,(graph_valid (V := Fin n) hb hw ht).cloud_entropy,he,add_div,sub_div,
    mul_div_cancel_left₀ _ (cast_pos n).ne']
  rfl

/-- Reference-free entropy formula. The selected law is the very same
    maximizing fixed law as in the likelihood formulation. -/
theorem entropy_limit (p : Dist Q) (h : 0 ≤ W) (ht : 0 ≤ t) :
    ∃ ν, Fixed p W t ν ∧
      (∀ ξ, Fixed p W t ξ → entropyValue W t ξ ≤ entropyValue W t ν) ∧
      Tendsto (graphEntropy p W t) atTop (𝓝 (entropyValue W t ν)) := by
  obtain ⟨ν,hf,hm,hl⟩ := nonnegative_limit p h ht
  refine ⟨ν,hf,fun ξ hx => ?_,?_⟩
  · rw [fixed_entropy h ht hx,fixed_entropy h ht hf]
    exact add_le_add_right (hm ξ hx) _
  rw [fixed_entropy h ht hf]
  apply ((tendsto_const_nhds.sub (known_limit p h t)).add hl).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  let : NeZero n := ⟨hn.ne'⟩
  exact (graph_entropy_eq p h ht n).symm

end
end Selection

