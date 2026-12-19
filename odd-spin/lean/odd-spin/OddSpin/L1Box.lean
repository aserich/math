module
public import OddSpin.CoordinatesLimit

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Completeness by coordinates with everywhere bounded representatives -/
open Set Moment
open scoped ENNReal
variable {u : ℕ → Box forest} {x : Box forest}

def CauchyBox (u : ℕ → Box forest) :=
  ∀ i, ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ∀ m ≥ N, distAt (u n) (u m) i < ε

def fast (N : ℕ → ℕ) (n : ℕ) := n + (Finset.range (n+1)).sup N
lemma fast_ge (N : ℕ → ℕ) (n : ℕ) : n ≤ fast N n := Nat.le_add_right ..
lemma fast_at (N : ℕ → ℕ) {n i : ℕ} (h : i≤n) : N i ≤ fast N n :=
  (Finset.le_sup (f:=N) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))).trans (Nat.le_add_left ..)

lemma fast_ae (hu : ∀ n, Cube (u n)) (hc : CauchyBox u) (i : ℕ) :
    ∃ φ : ℕ → ℕ, (∀ n, n ≤ φ n) ∧
      ∀ᵐ t ∂(axis forest i).law, ∃ z, Tendsto (fun j => u (φ j) i t) atTop (𝓝 z) := by
  choose N h using fun i' : ℕ => hc i ((1/2:ℝ)^i') (by positivity)
  let B := fun j : ℕ => ENNReal.ofReal ((1/2:ℝ)^j)
  have hb : ∑' j, B j ≠ ∞ := by
    unfold B
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_ne_top
  refine ⟨fast N,fast_ge N,Lp.ae_tendsto_of_cauchy_eLpNorm
    (f:=fun n => u (fast N n) i) (fun n => ((hu _).meas _).aestronglyMeasurable)
    (p:=1) le_rfl hb ?_⟩
  intro j n l h₁ h₂
  have hh := ((hu (fast N n)).int i).sub ((hu (fast N l)).int i)
  rw [eLpNorm_one_eq_lintegral_eNorm hh.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hh]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < (1/2:ℝ)^j)).mpr
    (h j _ (fast_at N h₁) _ (fast_at N h₂))

lemma sup_mono {f g : ℕ → ℝ} (hl : ∀ n, -1 ≤ f n) (hr : ∀ n, g n ≤ 1)
    (hle : ∀ n, f n ≤ g n) : limsup f atTop ≤ limsup g atTop := by
  have hb : IsBoundedUnder (· ≥ ·) atTop f := ⟨-1,eventually_map.mpr (Eventually.of_forall hl)⟩
  exact limsup_le_limsup (Eventually.of_forall hle)
    hb.isCoboundedUnder_le ⟨1,eventually_map.mpr (Eventually.of_forall hr)⟩

lemma ae_approach (hu : ∀ n, Cube (u n)) (hx : Cube x) (i : ℕ)
    (ha : ∀ᵐ t ∂(axis forest i).law, Tendsto (fun j => u j i t) atTop (𝓝 (x i t))) :
    Tendsto (fun j => distAt (u j) x i) atTop (𝓝 0) := by
  have h : Tendsto (fun j => distAt (u j) x i) atTop
      (𝓝 (∫ _ : (axis forest i).Ω, (0:ℝ) ∂(axis forest i).law)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1+1)
    · exact fun j => ((((hu j).meas i).sub (hx.meas i)).norm.aestronglyMeasurable)
    · exact integrable_const _
    · intro j
      exact Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs,abs_abs]; exact ((hu j).sub hx).bd i t
    filter_upwards [ha] with t ht
    simpa using (ht.sub_const (x i t)).abs
  simpa using h

lemma complete_cube (hu : ∀ n, Cube (u n)) (hc : CauchyBox u) :
    ∃ x, Cube x ∧ Approaches u x ∧
      ((∀ n, Heat.CDF (pair (u n))) → Heat.CDF (pair x)) := by
  choose φ hh h using fast_ae hu hc
  let x : Box forest := fun i t => limsup (fun n => u (φ i n) i t) atTop
  have hx : Cube x := by
    refine ⟨fun i => Measurable.limsup fun n => (hu _).meas i, fun i t => abs_le.mpr ⟨?_,?_⟩⟩
    · exact (limsup_const (f:=atTop (α:=ℕ)) (-1:ℝ)).symm.le.trans
        (sup_mono (fun _ => le_rfl) (fun _ => (abs_le.mp ((hu _).bd i t)).2)
          fun _ => (abs_le.mp ((hu _).bd i t)).1)
    exact le_trans (sup_mono (fun _ => (abs_le.mp ((hu _).bd i t)).1)
      (fun _ => le_rfl) (fun _ => (abs_le.mp ((hu _).bd i t)).2))
      (limsup_const (f:=atTop (α:=ℕ)) (1:ℝ)).le
  refine ⟨x,hx,?_,?_⟩
  · intro i
    have he := ae_approach (u:=u ∘ φ i) (fun _ => hu _) hx i (by
      filter_upwards [h i] with t ht
      obtain ⟨_,ht⟩ := ht
      unfold x; rw [ht.limsup_eq]; exact ht)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := hc i (ε/2) (by positivity)
    filter_upwards [eventually_ge_atTop N,Metric.tendsto_nhds.mp he (ε/2) (by positivity)] with n hn hl
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (dist_ge ..)] at hl ⊢
    exact (triangleAt (hu n) (hu (φ i n)) hx i).trans_lt
      ((add_lt_add (hN n hn _ (hn.trans (hh i n))) hl).trans_eq (by ring))
  intro hq
  refine ⟨⟨hx.pair_meas,fun t => ⟨?_,(le_abs_self _).trans (hx.pair_bd _)⟩⟩,?_⟩
  · exact (limsup_const (f:=atTop (α:=ℕ)) (0:ℝ)).symm.le.trans
      (sup_mono (fun _ => by norm_num) (fun _ => (abs_le.mp ((hu _).pair_bd t)).2)
        fun _ => ((hq _).range t).1)
  intro s t hst
  exact sup_mono (fun _ => (abs_le.mp ((hu _).pair_bd s)).1)
    (fun _ => (abs_le.mp ((hu _).pair_bd t)).2) fun _ => (hq _).mono hst


end
end OddSpin.Layer
