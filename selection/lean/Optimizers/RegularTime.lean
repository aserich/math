module
public import Optimizers.Value

@[expose] public section
namespace Selection.Optimizers
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L K : Rate Q} {μ ν : Trial Q} {v : Q → ℝ}
variable {N m : ℕ} {h δ s ε T z r opt : ℝ} {Ψ : Statistic Q}
variable {J : Type} [Fintype J] {V : J → Q → ℝ}

theorem time_derivative (H : Window W a b) (ht : 0 < t)
    (hd : DifferentiableAt ℝ (profile p W) t) (hm : Attains p W t μ) :
    deriv (profile p W) t = energy W μ := by
  let f := fun y => y * energy W μ
  have hh : HasDerivAt f (energy W μ) t := by
    simpa using (hasDerivAt_id' t).mul_const (energy W μ)
  have he : IsLocalMin (profile p W - f) t := by
    filter_upwards [le_mem_nhds ht] with y hy
    simp only [Pi.sub_apply,f]
    linarith [tangent H ht.le hy hm]
  exact sub_eq_zero.mp (he.hasDerivAt_eq_zero (hd.hasDerivAt.sub hh))

/-- The compactness argument only uses a lower support at the original time. -/
theorem optimizers_near (H : Window W a b) (ht : 0 ≤ t)
    (hm : Attains p W t μ) {D : Set (Trial Q)} (hc : IsClosed D)
    (hx : ∀ ν, Attains p W t ν → ν ∉ D) :
    ∀ᶠ u in 𝓝 t, ∀ ν, 0 ≤ u → Attains p W u ν → ν ∉ D := by
  let Z := ℝ × Trial Q
  let s := fun z : Z => max z.1 0
  have l : Valid (0:Rate Q) b := Valid.zero H.one
  have v : Varies fun _ : Z => (0:Rate Q) := l.fixed
  have hs : Continuous s := continuous_fst.max continuous_const
  have hr := response_ct p hs continuous_const continuous_snd @v (fun _ => l)
    (fun _ => H.bound) (fun _ => le_max_right _ _)
  have hv := value_ct p hs continuous_const continuous_snd @v (fun _ => l)
    (fun _ => H.bound) (fun _ => le_max_right _ _)
  have hl : Continuous (fun z : Z => profile p W t + (z.1-t)*energy W μ) :=
    continuous_const.add ((continuous_fst.sub continuous_const).mul continuous_const)
  have he := ((isClosed_eq hr continuous_snd).inter (isClosed_le hl hv)).inter
    (hc.preimage continuous_snd)
  have h := nearby he (z:=t) (by
    rintro ν ⟨⟨hf,hv'⟩,hd⟩
    change response p W (max t 0) 0 ν = ν at hf
    change profile p W t + (t-t)*energy W μ ≤ value p W (max t 0) 0 ν at hv'
    rw [max_eq_left ht] at hf
    rw [max_eq_left ht,sub_self,zero_mul,add_zero] at hv'
    exact hx _ ⟨hf,le_antisymm ((optimum H ht p).1.le hf) hv'⟩ hd)
  filter_upwards [h] with u hu ν hu0 hn hd
  refine hu ν ⟨⟨?_,?_⟩,hd⟩
  · change response p W (max u 0) 0 ν = ν
    rw [max_eq_left hu0]
    exact hn.1
  · change profile p W t + (u-t)*energy W μ ≤ value p W (max u 0) 0 ν
    rw [max_eq_left hu0,hn.2]
    exact tangent H ht hu0 hm


theorem equal_slopes (H : Window W a b) (ht : 0 < t)
    (hm : Attains p W t μ) (hc : ∀ ν, Attains p W t ν → energy W ν = energy W μ) :
    HasDerivAt (profile p W) (energy W μ) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero,Metric.tendsto_nhds]
  intro ε he
  have hc' : Continuous (energy W) := energy_ct continuous_const continuous_id
  have hh := optimizers_near H ht.le hm (isClosed_le (continuous_const (y:=ε))
    (hc'.dist (continuous_const (y:=energy W μ)))) (fun ν hv => by
      change ¬ ε ≤ dist (energy W ν) (energy W μ)
      rw [hc _ hv,dist_self]
      exact not_le.mpr he)
  have he' : Tendsto (fun h => t + h) (𝓝[≠] (0:ℝ)) (𝓝 t) := by
    have hh := (continuous_const.add continuous_id : Continuous (fun h => t+h)).tendsto 0
    rw [Pi.add_apply,add_zero] at hh
    exact hh.mono_left nhdsWithin_le_nhds
  filter_upwards [he'.eventually hh,he'.eventually (le_mem_nhds ht),eventually_mem_nhdsWithin]
    with h hu h₀ hn
  change 0 ≤ t+h at h₀
  change h ≠ 0 at hn
  obtain ⟨ν,hf,hg,_⟩ := (optimum H h₀ p).1
  have hv : Attains p W (t+h) ν := ⟨hf,hg⟩
  have hp := tangent H ht.le h₀ hm
  have hq := tangent H h₀ ht.le hv
  have hd : dist (energy W ν) (energy W μ) < ε := not_le.mp (hu ν h₀ hv)
  rw [Real.dist_eq,abs_lt] at hd
  rw [smul_eq_mul,← div_eq_inv_mul,Real.dist_eq,abs_lt]
  rcases lt_or_gt_of_ne hn with hn|hn
  · rw [lt_sub_iff_add_lt,sub_lt_iff_lt_add,lt_div_iff_of_neg hn,div_lt_iff_of_neg hn]
    constructor <;> nlinarith
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ hn,sub_lt_iff_lt_add,div_lt_iff₀ hn]
    constructor <;> nlinarith
end
end Selection.Optimizers
