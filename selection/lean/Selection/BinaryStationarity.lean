module
public import Selection.BinaryPolar

/-! Transform and mean-preserving directional notions of criticality. -/
@[expose] public section
open Real Finset Filter Topology Selection
noncomputable section
namespace Sparse.Binary
variable {μ ν ρ τ : Trial Bool} {c δ b u : ℝ} {p : Law} {ξ : Eval ℝ}

def transform (c δ : ℝ) (ν : Eval ℝ) (y : ℝ) := ν (fun z => g c δ (y*z))

theorem transform_kernel (c δ : ℝ) (ν : Trial Bool) (x : Law) :
    transform c δ (image ν) (mean x) = av ν (K c δ x) - 1 := by
  have he (y : Law) : g c δ (mean x * mean y) = K c δ x y - 1 := by
    unfold K g phi
    rw [mul_assoc δ]; ring
  have hc : Continuous (K c δ x) :=
    (K_ct c δ).comp (continuous_const.prodMk continuous_id)
  simp only [transform,image,push,he,av_sub ν hc continuous_const,av_const]

theorem test_kernel (c δ : ℝ) (μ ν : Trial Bool) :
    image μ (transform c δ (image ν)) = kernel c δ μ ν - 1 := by
  simp only [image,push,kernel] -- unfold the outer integral below
  change av μ (fun x => transform c δ (image ν) (mean x)) = _
  simp only [transform_kernel,av_sub μ (K_avg _ _ _) continuous_const,av_const]

theorem transform_ext (hδ : |δ| < c) (hd : δ ≠ 0) (hm : Bary p μ) (hn : Bary p ν)
    (he : ∀ y ∈ Set.Icc (-1:ℝ) 1, transform c δ (image ν) y = transform c δ (image μ) y) :
    ν = μ := by
  have heq (τ : Trial Bool) : kernel c δ τ ν = kernel c δ τ μ := by
    have hh : image τ (transform c δ (image ν)) = image τ (transform c δ (image μ)) :=
      congrArg (av τ) (funext fun x => he _ (abs_le.mp (range_mean x)))
    rwa [test_kernel,test_kernel,sub_left_inj] at hh
  exact directional_ext hδ hd hm hn (fun ρ _ => by rw [heq,heq μ,sub_self,sub_self])

def Pdirection (p : Law) (c δ u : ℝ) (ξ : Eval ℝ) (μ ν : Trial Bool) :=
  fun s => potential p c δ u ξ (image (chord p μ ν s))

def variation (c δ u : ℝ) (μ ν β : Trial Bool) :=
  u * ((image ν (transform c δ (image β)) - image ν (transform c δ (image μ))) -
    (image μ (transform c δ (image β)) - image μ (transform c δ (image μ))))

theorem directional_derivative (hx : Valid (push ξ (mark c δ)) b)
    (hw : ∀ i, link c δ i ∈ Set.Icc 0 b) (hu : 0 ≤ u) (p : Law) (μ ν : Trial Bool) :
    RightRate (Pdirection p c δ u ξ μ ν) 0
      (variation c δ u μ ν (response p (link c δ) (u/2) (push ξ (mark c δ)) μ)) := by
  have hv := bethe_direction hx hw (div_nonneg hu (by norm_num : (0:ℝ) ≤ 2)) p μ ν
  let β := response p (link c δ) (u/2) (push ξ (mark c δ)) μ
  have he : variation c δ u μ ν β = u/2 *
      (slotSlope (link c δ) μ ν β - slotSlope (link c δ) μ ν μ) := by
    simp only [variation,test_kernel,slot_kernel]
    ring
  rw [he]
  refine Tendsto.congr' ?_ hv
  exact Eventually.of_forall fun s => by
    simp only [Pdirection,normalization p _ ξ hx hw hu,add_sub_add_right_eq_sub]

/-- At positive time stationarity along every chord of the barycentric
slice is equivalent to the posterior fixed-point equation. -/
theorem stationary_iff (hx : Valid (push ξ (mark c δ)) b)
    (hw : ∀ i, link c δ i ∈ Set.Icc 0 b) (hδ : |δ| < c) (hd : δ ≠ 0)
    (hu : 0 < u) (hm : Bary p μ) :
    (∀ ν, Bary p ν → RightRate (Pdirection p c δ u ξ μ ν) 0 0) ↔
      gamma p c δ u ξ (image μ) = image μ := by
  rw [← fixed_iff]
  let β := response p (link c δ) (u/2) (push ξ (mark c δ)) μ
  constructor
  · intro hs
    refine directional_ext hδ hd hm (response_bary hx hw (by positivity) p μ) ?_
    intro ν hn
    have he := tendsto_nhds_unique (directional_derivative hx hw hu.le p μ ν) (hs ν hn)
    change variation c δ u μ ν β = 0 at he
    simp only [variation,test_kernel] at he
    exact sub_eq_zero.mp (by linarith [(mul_eq_zero.mp he).resolve_left hu.ne'])
  intro he ν _
  have hh := directional_derivative hx hw hu.le p μ ν
  rw [he] at hh
  simpa only [variation,sub_self,mul_zero] using hh

theorem critical_iff (hx : Valid (push ξ (mark c δ)) b)
    (hw : ∀ i, link c δ i ∈ Set.Icc 0 b) (hδ : |δ| < c) (hd : δ ≠ 0)
    (hu : 0 ≤ u) (hm : Bary p μ) :
    (∀ y ∈ Set.Icc (-1:ℝ) 1, transform c δ (gamma p c δ u ξ (image μ)) y =
      transform c δ (image μ) y) ↔ gamma p c δ u ξ (image μ) = image μ := by
  have he : gamma p c δ u ξ (image μ) =
      image (response p (link c δ) (u/2) (push ξ (mark c δ)) μ) := by
    rw [response,incoming,gamma]
  rw [he]
  exact ⟨fun h => congrArg image (transform_ext hδ hd hm
    (response_bary hx hw (by positivity) p μ) h),fun h _ _ => by rw [h]⟩

theorem stationary_zero (hx : Valid (push ξ (mark c δ)) b)
    (hw : ∀ i, link c δ i ∈ Set.Icc 0 b) (p : Law) (μ ν : Trial Bool) :
    RightRate (Pdirection p c δ 0 ξ μ ν) 0 0 := by
  simpa [variation] using directional_derivative hx hw le_rfl p μ ν
