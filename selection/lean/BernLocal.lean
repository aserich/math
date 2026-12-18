import CountLaw
open Selection Real Finset Filter Topology
noncomputable section
namespace Sparse.Edges
variable {S Y : Type} [Fintype S] [Fintype Y] {v : Y → ℝ} {a b ε : ℝ}

theorem uniform_gain (hb : 1 ≤ b) (hv : v ∈ box Y 0 b) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ q : Selection.Dist Y,
    cost q ((n:ℝ)⁻¹ • point v) ≤ (n:ℝ)⁻¹ * (phi (q.E v) + ε) := by
  let L := point v
  have r : Valid L b := Valid.point hb hv
  let G := fun z : ℝ × Selection.Dist Y => av (update z.2 (max z.1 0 • L)) (gain L)
  have hc : Continuous G := by
    apply (av_ct r.gain_ct).comp
    exact Varies.update_ct (G := fun z : ℝ × Selection.Dist Y => max z.1 0 • L)
      (Varies.scale (G := fun _ => L) r.fixed (continuous_fst.max continuous_const))
      (fun z => r.scale (le_max_right _ _)) continuous_snd
  have compact : IsCompact (Set.Icc (0:ℝ) 1 ×ˢ (Set.univ : Set (Selection.Dist Y))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨δ,hd,h⟩ := Metric.uniformContinuousOn_iff.mp
    (compact.uniformContinuousOn_of_continuous hc.continuousOn) ε he
  filter_upwards [tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop |>.eventually
    (gt_mem_nhds (lt_min hd zero_lt_one))] with n hn
  change (n:ℝ)⁻¹ < min δ 1 at hn
  intro q
  have h0 : 0 ≤ (n:ℝ)⁻¹ := by positivity
  have h1 := h ((n:ℝ)⁻¹,q) ⟨⟨h0,(lt_min_iff.mp hn).2.le⟩,Set.mem_univ _⟩
    (0,q) ⟨⟨le_rfl,zero_le_one⟩,Set.mem_univ _⟩
    (by simpa [Prod.dist_eq,Real.dist_eq,abs_of_nonneg h0] using (lt_min_iff.mp hn).1)
  simp only [G,Real.dist_eq,max_eq_left h0,max_self,zero_smul,update_zero,av_pure] at h1
  refine ((r.scale h0).cost_bounds q).2.trans ?_
  change av _ (fun x => (n:ℝ)⁻¹ * gain L x) ≤ _
  rw [av_left]
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mp (le_of_abs_le h1.le)) h0

def bitEntropy (p : Selection.Dist S) (w : S → ℝ) :=
  weighted p entropy ((p : S → ℝ) * w) + weighted p entropy ((p : S → ℝ) * (1-w))

theorem bit_formula (p : Selection.Dist S) {w : S → ℝ} (hw : w ∈ box S 0 b)
    (ha : 0 ≤ a) (hab : a*b < 1) :
    bitEntropy p (a • w) = entropy p - a*p.E (fun x => phi (w x)) + a*phi (p.E w) +
      (phi (1-a*p.E w) - p.E (fun x => phi (1-a*w x))) := by
  have h : 0 ≤ 1 - a • w := fun x => sub_nonneg.mpr
    ((mul_le_mul_of_nonneg_left (hw x).2 ha).trans hab.le)
  rw [bitEntropy, weighted_entropy _ (smul_nonneg ha (box_nn hw)), weighted_entropy _ h]
  have hw1 : p.E (a • w) = a * p.E w := p.left _ _
  have hw0 : p.E (1-a • w) = 1-a*p.E w := by
    change p.E (fun i => 1 - a * w i) = _
    rw [p.sub,p.const,p.left]
  rw [hw0,hw1]
  simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.one_apply,p.sub,p.left,
    xl_mul, p.add,mul_sub,mul_one]
  unfold entropy phi xl
  simp only [p.sub,p.const,p.left,p.add]
  ring

theorem absent_bound {w : ℝ} (hw : w ∈ Set.Icc (0:ℝ) b)
    (ha : 0 ≤ a) (hab : a*b < 1) :
    phi (1-a*w) ∈ Set.Icc (0:ℝ) ((a*b)^2) := by
  have hs := mul_le_mul_of_nonneg_left hw.2 ha
  have hp := sub_pos.mpr (hs.trans_lt hab)
  refine ⟨phi_nn hp.le,?_⟩
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp) hp.le
  unfold phi
  nlinarith [pow_le_pow_left₀ (mul_nonneg ha hw.1) hs 2]

theorem local_step (p : Selection.Dist S) (f : S → Y)
    (hb : 1 ≤ b) (hv : v ∈ box Y 0 b) (ha : 0 ≤ a) (hab : a*b < 1)
    (hc : ∀ q : Selection.Dist Y,
      cost q (a • point v) ≤ a * (phi (q.E v) + ε)) :
    |av (update p (a • point (v ∘ f))) entropy - bitEntropy p (a • (v ∘ f))| ≤
      a*ε + (a*b)^2 := by
  have r := (Valid.point hb hv).scale ha
  have hs : Valid (a • point (v ∘ f)) b := r.pull f
  have hw : v ∘ f ∈ box S 0 b := fun i => hv _
  rw [hs.cloud_entropy,bit_formula p hw ha hab]
  have hk : known p (a • point (v ∘ f)) = a*p.E (fun i => phi ((v ∘ f) i)) :=
    p.left _ _
  rw [hk]
  have hu : cost p (a • point (v ∘ f)) ≤ a*(phi (p.E (v ∘ f)) + ε) := by
    change cost p (pull (a • point v) f) ≤ _
    rw [r.pull_cost]
    simpa [Dist.image_E,Function.comp_def] using hc (p.image f)
  have hl : a * phi (p.E (v ∘ f)) ≤ cost p (a • point (v ∘ f)) := (hs.cost_bounds p).1
  have hm := absent_bound (p.bounds hw) ha hab
  have hn := p.nonneg (f := fun x => phi (1-a*(v ∘ f) x))
    (fun i => (absent_bound (hw i) ha hab).1)
  have ht := (p.mono (f := fun x => phi (1-a*(v ∘ f) x)) (g := fun _ => (a*b)^2)
    (fun i => (absent_bound (hw i) ha hab).2)).trans_eq (p.const _)
  rw [abs_le]
  constructor <;> linarith [hm.1,hm.2]
end Sparse.Edges
