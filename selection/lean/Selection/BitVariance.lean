module
public import Selection.BitProduct

/-! Efron–Stein for an inhomogeneous Bernoulli graph, retaining the rare-edge
factor. We first condition on the labels, then bound the sensitivity of the
conditional mean. -/
@[expose] public section
open Selection Real Finset
noncomputable section
namespace Sparse.SBM
variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X]
  {C t : ℝ} {w v : I → ℝ} {f : (I → Bool) → ℝ}

def Osc (f : (I → Bool) → ℝ) (C : ℝ) :=
  ∀ y i, |f (Function.update y i true) - f (Function.update y i false)| ≤ C

omit [Fintype I] in
theorem Osc.smooth_bound (hf : Osc f C) (i : I) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Osc (smooth i t f) C := by
  intro y j
  by_cases h : j = i
  · have hn := (abs_nonneg _).trans (hf y j)
    simp [SBM.smooth,h,hn]
  simp only [SBM.smooth,Function.update_comm h]
  rw [show ∀ a b c d : ℝ, (1-t)*a + t*b - ((1-t)*c + t*d) =
    (1-t)*(a-c) + t*(b-d) from fun _ _ _ _ => by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
  refine (add_le_add (mul_le_mul_of_nonneg_left (hf _ j) (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (hf _ j) ht.1)).trans ?_
  exact le_of_eq (by ring)

omit [Fintype I] in
theorem Osc.square (hf : Osc f C) (i : I) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (y : I → Bool) :
    smooth i t (fun z => f z ^ 2) y ≤ (smooth i t f y)^2 + t * C^2 := by
  let a := f (Function.update y i false)
  let b := f (Function.update y i true)
  have he : (b-a)^2 ≤ C^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hf y i) _
  change (1-t)*a^2 + t*b^2 ≤ ((1-t)*a+t*b)^2 + t*C^2
  nlinarith only [mul_le_mul_of_nonneg_left he ht.1,sq_nonneg (t*(b-a))]

theorem bit_variance (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) 1) (hf : Osc f C) :
    (bits w).E (fun y => f y ^ 2) ≤ ((bits w).E f)^2 + ∑ i, w i * C^2 := by
  suffices ∀ s : Finset I, ∀ g, Reads s g → Osc g C →
      (bits w).E (fun y => g y ^ 2) ≤ ((bits w).E g)^2 + ∑ i ∈ s, w i * C^2 from
    this univ f (reads_all _) hf
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro g hg _
    have h : g = fun _ => g (fun _ => false) := by
      funext y
      exact hg _ _ (by simp)
    rw [h]; simp
  | @insert i s hi ih =>
    intro g hg h
    have hu := ih _ (reads_avg hg (w i)) (h.smooth_bound i (hw i))
    rw [← average_bit w i (hw i) g] at hu
    have ht := (bits w).mono (h.square i (hw i))
    rw [← average_bit w i (hw i),Dist.add,Dist.const] at ht
    rw [sum_insert hi]
    linarith

theorem bit_sensitivity (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) 1)
    (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1) (hf : Osc f C) :
    |(bits w).E f - (bits v).E f| ≤ ∑ i, |w i - v i| * C := by
  suffices ∀ s : Finset I, ∀ g, Reads s g → Osc g C →
      |(bits w).E g - (bits v).E g| ≤ ∑ i ∈ s, |w i - v i| * C from
    this univ f (reads_all _) hf
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro g hg _
    have h : g = fun _ => g (fun _ => false) := by
      funext y
      exact hg _ _ (by simp)
    rw [h]; simp
  | @insert i s hi ih =>
    intro g hg h
    have hu := ih _ (reads_avg hg (v i)) (h.smooth_bound i (hv i))
    rw [average_bit w i (hw i),average_bit v i (hv i),sum_insert hi]
    refine (abs_sub_le _ ((bits w).E (smooth i (v i) g)) _).trans (add_le_add ?_ hu)
    rw [← Dist.sub]
    apply Dist.abs_bound
    intro y
    have he : smooth i (w i) g y - smooth i (v i) g y =
        (w i - v i) * (g (Function.update y i true) - g (Function.update y i false)) := by
      unfold smooth; ring
    rw [he,abs_mul]
    exact mul_le_mul_of_nonneg_left (h y i) (abs_nonneg _)

theorem efron_stein {n : ℕ} (p : Selection.Dist X)
    {W : Config X n → I → ℝ} {A D : ℝ} (hW : ∀ x i, W x i ∈ Set.Icc (0:ℝ) 1)
    (hA : ∀ x, ∑ i, W x i ≤ A) (hD : ∀ x j b,
       ∑ i, |W x i - W (Function.update x j b) i| ≤ D) (hc : 0 ≤ C) (hf : Osc f C) :
    let P := mix (iid p n) (fun x => bits (W x))
    P.E (fun y => (f y - P.E f)^2) ≤ A*C^2 + n*(D*C)^2 := by
  intro P
  let g := fun x => (bits (W x)).E f
  have he : P.E f = (iid p n).E g := mix_E _ _ _
  have bound (x : Config X n) (j : Fin n) (b : X) :
      |g x - g (Function.update x j b)| ≤ D*C := by
    refine (bit_sensitivity (hW _) (hW _) hf).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hD x j b) hc
  have hv := iid_variance p bound
  have ha (x) : (bits (W x)).E (fun y => f y ^ 2) ≤ g x ^ 2 + A*C^2 := by
    refine (bit_variance (hW x) hf).trans (add_le_add le_rfl ?_)
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hA x) (sq_nonneg _)
  have ht := (iid p n).mono ha
  rw [Dist.add,Dist.const,← mix_E (iid p n) (fun x => bits (W x)) (fun y => f y ^ 2)] at ht
  rw [P.square,he]
  change P.E _ ≤ _ at ht
  linarith

