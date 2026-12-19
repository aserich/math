module

public import OddSpin.Support

@[expose] public section
open MeasureTheory Real Filter Topology Set
namespace OddSpin.Heat
noncomputable section

/-! # Strict one-step parameters for every arity

The variational test and replicon test are continuous jointly in the
cut position and the mass. We keep a whole interval of strict signs
on either side and apply the intermediate value theorem. A derivative
with respect to the mass is unnecessary.
-/

lemma compact_sign {X : Type*} [TopologicalSpace X] {x : X} {F : X × ℝ → ℝ}
    {S : Set ℝ} (h : IsCompact S) (hf : Continuous F) (hs : ∀ y ∈ S, 0 < F (x,y)) :
    ∀ᶠ u in 𝓝 x, ∀ y ∈ S, 0 < F (u,y) := by
  have he : ({x} : Set X) ×ˢ S ⊆ {p | 0 < F p} := by
    rintro ⟨u,z⟩ ⟨h,hz⟩
    change u = x at h
    subst u
    exact hs z hz
  obtain ⟨U,V,hu,_,h₁,h₂,h₃⟩ :=
    generalized_tube_lemma isCompact_singleton h (isOpen_lt continuous_const hf) he
  filter_upwards [hu.mem_nhds (h₁ (mem_singleton _))] with u hu'
  exact fun z hz => h₃ ⟨hu',h₂ hz⟩

lemma interior_mass {P : Coeff → Prop} (h : ∀ᶠ m in 𝓝 full, P m) :
    ∃ m : Coeff, m.val ∈ Ioo (0:ℝ) 1 ∧ P m := by
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp h
  obtain ⟨u,hu,h₁⟩ := exists_between (max_lt (show (0:ℝ) < 1 by norm_num)
    (show 1-ε < 1 by linarith))
  have ht := max_lt_iff.mp hu
  refine ⟨⟨u,ht.1.le,h₁.le⟩,⟨ht.1,h₁⟩,he ?_⟩
  change dist u (1:ℝ) < ε
  rw [dist_eq,abs_lt]
  constructor <;> linarith [ht.2]

lemma interior_root {f : Coeff → ℝ → ℝ} {P : Coeff × ℝ → Prop}
    {v : ℝ} (hf : Continuous (Function.uncurry f))
    (hn : ∀ t ∈ Ioo (0:ℝ) v, f full t < 0) (hp : ∀ t, v < t → 0 < f full t)
    (hv : 0 < v) (he : ∀ᶠ a in 𝓝 (full,v), P a) :
    ∃ m : Coeff, ∃ w : ℝ, m.val ∈ Ioo (0:ℝ) 1 ∧ f m w = 0 ∧ P (m,w) := by
  rw [nhds_prod_eq] at he
  obtain ⟨p,hp',q,hq,h⟩ := eventually_prod_iff.mp he
  obtain ⟨l,u,hu,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp hq
  obtain ⟨a,ha,hav⟩ := exists_between (max_lt hv hu.1)
  obtain ⟨b,hb,hbu⟩ := exists_between hu.2
  have h₁ := max_lt_iff.mp ha
  have h₂ : ∀ᶠ m in 𝓝 full, f m a < 0 :=
    ((hf.comp (continuous_id.prodMk continuous_const)).continuousAt).eventually
      (gt_mem_nhds (hn a ⟨h₁.1,hav⟩))
  have h₃ : ∀ᶠ m in 𝓝 full, 0 < f m b :=
    ((hf.comp (continuous_id.prodMk continuous_const)).continuousAt).eventually (lt_mem_nhds (hp b hb))
  obtain ⟨m,hm,hp'',ha',hb'⟩ := interior_mass (hp'.and (h₂.and h₃))
  have hcont : Continuous (f m) := hf.comp (continuous_const.prodMk continuous_id)
  obtain ⟨w,hw,hz⟩ := intermediate_value_Ioo (hav.trans hb).le hcont.continuousOn
    (show (0:ℝ) ∈ Ioo (f m a) (f m b) from ⟨ha',hb'⟩)
  exact ⟨m,w,hm,hz,h hp'' (hi ⟨h₁.2.trans hw.1,hw.2.trans hbu⟩)⟩

theorem find_reference {k : ℕ} (hk : 2 ≤ k) : Nonempty (Reference k) := by
  obtain ⟨d,v,hd,hdv,hv⟩ := shock hk
  obtain ⟨r,hdr,hrv⟩ := exists_between hdv
  have h₀ := hv.pos
  have hr := hd.pos.trans hdr
  let q := fun p : Coeff × ℝ => gamma p.1 p.2 p.2
  let c := fun p : Coeff × ℝ => p.2/q p^k
  let z := (full,v)
  let M := c z+1
  have hq : q z ∈ Ioo (0:ℝ) 1 := by
    change gamma full v v ∈ _
    rw [rs_gamma h₀.le h₀.le]
    exact ⟨Q_pos h₀,Q_lt h₀.le⟩
  have hh : Continuous q := continuous_gamma continuous_fst continuous_snd continuous_snd
  have hq' : ∀ᶠ p in 𝓝 z, q p ∈ Ioo (0:ℝ) 1 :=
    hh.continuousAt.eventually (Ioo_mem_nhds hq.1 hq.2)
  have hc : ContinuousAt c z :=
    continuousAt_snd.div (hh.continuousAt.pow _) (pow_ne_zero _ hq.1.ne')
  have hm : ∀ᶠ p in 𝓝 z, c p < M := hc.eventually (gt_mem_nhds (lt_add_one _))
  have hpos : 0 < M := add_pos (div_pos h₀ (pow_pos hq.1 _)) one_pos
  have hn : ∀ᶠ p in 𝓝 z, ∀ t ∈ Icc r M, 0 < testN k p.1 p.2 t := by
    apply compact_sign (F:=fun p : (Coeff × ℝ) × ℝ => testN k p.1.1 p.1.2 p.2)
      isCompact_Icc (testN_cont _ continuous_fst.fst continuous_fst.snd continuous_snd)
    intro t ht
    change 0 < testN k full v t
    rw [rs_testN _ h₀.le (hr.le.trans ht.1)]
    exact hd.above _ (hdr.trans_le ht.1)
  have ha : ∀ᶠ p in 𝓝 z, ∀ t ∈ Icc (1/M) r, 0 < -testA k p.1 p.2 t := by
    apply compact_sign (F:=fun p : (Coeff × ℝ) × ℝ => -testA k p.1.1 p.1.2 p.2)
      isCompact_Icc (testA_cont _ continuous_fst.fst continuous_fst.snd continuous_snd).neg
    intro t ht
    have ht' := (one_div_pos.mpr hpos).trans_le ht.1
    change 0 < -testA k full v t
    rw [rs_testA _ h₀.le ht'.le]
    exact neg_pos.mpr (hv.neg t ⟨ht',ht.2.trans_lt hrv⟩)
  have hw : ∀ᶠ p in 𝓝 z, r < p.2 := continuousAt_snd.eventually (lt_mem_nhds hrv)
  obtain ⟨m,w,hmi,hz,hq₁,hcm,hn₁,ha₁,hw₁⟩ := interior_root
    (f:=fun m t => testA k m t t)
    (testA_cont k continuous_fst continuous_snd continuous_snd)
    (fun t ht => by rw [rs_testA _ ht.1.le ht.1.le];exact hv.neg _ ht)
    (fun t ht => by rw [rs_testA _ (h₀.trans ht).le (h₀.trans ht).le]; exact hv.above _ ht) h₀
    (hq'.and (hm.and (hn.and (ha.and hw))))
  have hw' : 0 < w := hr.trans hw₁
  have hc' : 0 < c (m,w) := div_pos hw' (pow_pos hq₁.1 _)
  exact stable_reference hk hmi hq₁ hw' hc'
    (div_mul_cancel₀ _ (pow_ne_zero k hq₁.1.ne')) rfl hz hcm.le hw₁ hn₁
    (fun t ht => neg_pos.mp (ha₁ t ht))

end
end OddSpin.Heat
