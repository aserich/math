module
public import Selection.Gain

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

/-- Small positive increments suffice, including at the left endpoint. -/
theorem right_lower {F : ℝ → ℝ} {a b d : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn F (Set.Icc a b))
    (h : ∀ x ∈ Set.Ico a b, ∀ e < d,
      ∀ᶠ s in 𝓝[>] (0:ℝ), s * e ≤ F (x+s) - F x) :
    (b-a)*d ≤ F b - F a := by
  rcases hab.eq_or_lt with he|hl
  · simp [he]
  by_contra! hgap
  obtain ⟨e,he,hed⟩ := exists_between ((div_lt_iff₀ (sub_pos.mpr hl)).mpr
    (by rwa [mul_comm]))
  obtain ⟨c,hec,hcd⟩ := exists_between hed
  have hp := (div_lt_iff₀ (sub_pos.mpr hl)).mp he
  let G := fun x => F x - x * e
  have cg : ContinuousOn G (Set.Icc a b) :=
    hc.sub (continuousOn_id.mul continuousOn_const)
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) cg
  have hx' : x < b := hx.2.lt_of_ne (by
    rintro rfl
    have hu := hm (Set.left_mem_Icc.mpr hab)
    change F a - a * e ≤ F x - x * e at hu
    linarith)
  obtain ⟨s,hs,hb,hs'⟩ := (eventually_mem_nhdsWithin.and
    (((gt_mem_nhds (sub_pos.mpr hx')).filter_mono nhdsWithin_le_nhds).and
      (h x ⟨hx.1,hx'⟩ c hcd))).exists
  change 0 < s at hs
  change s < b-x at hb
  have hh := hm (show x+s ∈ Set.Icc a b from ⟨by linarith [hx.1],by linarith⟩)
  change F (x+s) - (x+s)*e ≤ F x - x*e at hh
  nlinarith [mul_pos hs (sub_pos.mpr hec)]

def RightRate (F : ℝ → ℝ) (x d : ℝ) : Prop :=
  Tendsto (fun s => (F (x+s)-F x)/s) (𝓝[>] 0) (𝓝 d)

theorem RightRate.bound {F : ℝ → ℝ} {x d e : ℝ} (h : RightRate F x d)
    (he : e < d) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), s * e ≤ F (x+s) - F x := by
  filter_upwards [h.eventually (lt_mem_nhds he),eventually_mem_nhdsWithin] with s h' hs
  change 0 < s at hs
  exact (mul_comm s e).trans_le ((lt_div_iff₀ hs).mp h').le

theorem rate_lower {F : ℝ → ℝ} {a b d : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn F (Set.Icc a b))
    (h : ∀ x ∈ Set.Ico a b, ∃ d', RightRate F x d' ∧ d ≤ d') :
    (b-a)*d ≤ F b - F a := by
  refine right_lower hab hc fun x hx e he => ?_
  obtain ⟨d',r,h'⟩ := h x hx
  exact r.bound (he.trans_le h')

variable {S : Type} {L K : Rate S} {a b : ℝ}

def blend (L K : Rate S) (x : ℝ) := (1-x) • L + x • K

@[simp] theorem blend_zero (L K : Rate S) : blend L K 0 = L := by simp [blend]
@[simp] theorem blend_one (L K : Rate S) : blend L K 1 = K := by simp [blend]

theorem Valid.mix (r : Valid L b) (k : Valid K b) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    Valid (blend L K x) b :=
  (r.scale (sub_nonneg.mpr hx.2)).plus (k.scale hx.1)

theorem blend_var (r : Regular L) (k : Regular K) {Z : Type} [TopologicalSpace Z]
    {s : Z → ℝ} (hs : Continuous s) : Varies fun z => blend L K (s z) := by
  intro A _ a f ha hf
  exact ((continuous_const.sub (hs.comp ha)).mul (r.vary hf)).add
    ((hs.comp ha).mul (k.vary hf))

def commonRate (L K : Rate S) (x s : ℝ) := max (1-x-s) 0 • L + x • K

theorem common_var (r : Regular L) (k : Regular K) (x : ℝ) :
    Varies (commonRate L K x) := by
  intro Z _ a f ha hf
  exact ((continuous_const.sub ha).max continuous_const |>.mul (r.vary hf)).add
    (continuous_const.mul (k.vary hf))

theorem common_left (L K : Rate S) {x s : ℝ} (hs : s ≤ 1 - x) :
    commonRate L K x s + s • L = blend L K x := by
  rw [commonRate,blend,max_eq_left (sub_nonneg.mpr hs),add_right_comm,← add_smul,sub_add_cancel]

theorem common_right (L K : Rate S) {x s : ℝ} (hs : s ≤ 1 - x) :
    commonRate L K x s + s • K = blend L K (x+s) := by
  rw [commonRate,blend,max_eq_left (sub_nonneg.mpr hs),add_assoc,← add_smul,sub_add_eq_sub_sub]

variable [Fintype S]

theorem Valid.blend_ct (r : Valid L b) (k : Valid K b) (p : Dist S) :
    ContinuousOn (fun x => cost p (blend L K x)) (Set.Icc (0:ℝ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact Varies.cost_ct (blend_var r.toRegular k.toRegular continuous_subtype_val)
    (fun z => r.mix k z.property) continuous_const

theorem Valid.blend_rate (r : Valid L b) (k : Valid K b) (p : Dist S)
    {x : ℝ} (hx : x ∈ Set.Ico (0:ℝ) 1) :
    RightRate (fun z => cost p (blend L K z)) x
      (av (update p (blend L K x)) (gain K) - av (update p (blend L K x)) (gain L)) := by
  have h : Varies (commonRate L K x) := common_var r.toRegular k.toRegular x
  have w (s : ℝ) : Valid (commonRate L K x s) b :=
    (r.scale (le_max_right _ _)).plus (k.scale hx.1)
  have hc := (k.increment_ct @h w (continuous_const (y := p)) continuous_id).sub
    (r.increment_ct @h w (continuous_const (y := p)) continuous_id)
  have ht := hc.continuousAt (x := 0) |>.tendsto
  have hz : commonRate L K x 0 = blend L K x := by
    simpa using common_left L K (s := 0) (sub_nonneg.mpr hx.2.le)
  simp only [Pi.sub_apply,id_eq,hz,k.perTime_zero,r.perTime_zero] at ht
  apply (ht.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))).congr'
  filter_upwards [eventually_mem_nhdsWithin,
    (ge_mem_nhds (sub_pos.mpr hx.2)).filter_mono nhdsWithin_le_nhds] with s hs h'
  change 0 < s at hs
  change s ≤ 1-x at h'
  rw [← common_right L K h',← common_left L K h',
    (w s).cost_increment k p hs.le,(w s).cost_increment r p hs.le]
  rw [Pi.sub_apply]
  field_simp
  ring

theorem Valid.cost_compare (r : Valid L b) (k : Valid K b) (p : Dist S)
    {c : ℝ} (h : ∀ x ∈ Set.Icc (0:ℝ) 1, c ≤
      av (update p (blend L K x)) (gain K) - av (update p (blend L K x)) (gain L)) :
    c ≤ cost p K - cost p L := by
  have hh := rate_lower zero_le_one (r.blend_ct k p) (d := c)
    (fun x hx => ⟨_,r.blend_rate k p hx,h x ⟨hx.1,hx.2.le⟩⟩)
  simpa using hh

end
end Selection

