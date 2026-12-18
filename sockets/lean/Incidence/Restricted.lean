module
public import Incidence.Constrained
public import Sockets.Limit

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} {n k N : ℕ} {a b C t δ ε : ℝ} {I : Finset (Fin n)}
  {tag : Fin k → Y} {i j : Fin k} {r : Fin n} {ρ : Pattern k}
  {e : Design n tag} {v : Design (n+1) tag}

variable {Bf : Buffers I k}

variable [Fintype S] [Fintype Q] [DecidableEq Y] [Nonempty S] [NeZero n]
  {M : Model S Q k} {Ψ : Tests Q k} {α₀ : ℝ} [NeZero N]

variable {h c : ℝ} {U : (Fin k → Trial Q) → Dist S → ℝ}

variable {η θ α γ : ℝ} {D m L : ℕ}


variable {Z : Set (Fin k → Trial Q)} {A : Sheet Q k n}
def Restricted (M : Model S Q k) (tag : Fin k → Y) (Z : Set (Fin k → Trial Q)) :=
  ∀ (n : ℕ) [NeZero n] (I : Finset (Fin n)) (hA : (free (cold Q k I)).Nonempty)
    (N : ℕ) [NeZero N], Supports (rowBenchmark M tag hA N) Z

omit [NeZero N] in
theorem Ready.ideal_on (l : Ready M tag b) (hA : (free A).Nonempty) (N : ℕ)
    (h : Choice P M.routing t) (ht : t ∈ Set.Icc (0:ℝ) 1) (r : Balanced Ψ)
    (hZ : Supports (rowBenchmark M tag hA N) Z)
    (hc : ∀ μ ∈ Z, insertion M t μ ≤ c+penaltySum Ψ μ (B M (stage Q k t) μ)) :
    (1-t)*((joint P).E (idealPay M tag hA N) - k*rowBenchmark M tag hA N (H M.factor)) ≤
      (1-t)*c + (joint P).E (idealTest M tag hA N Ψ) := by
  have hd := benchmark_mean M tag hA N
  have hi := l.sound.insertion_ct ht
  have hb : Continuous fun μ => penaltySum Ψ μ (B M (stage Q k t) μ) := r.vary continuous_id (l.sound.B_ct (stage_allowed Q k l.ge ht))
  have hz := hZ.le hd.toRules hi (continuous_const (y := c) |>.add hb) hc
  change rowBenchmark _ _ _ _ _ ≤ rowBenchmark M tag hA N
    (fun μ => c + penaltySum Ψ μ (B M (stage Q k t) μ)) at hz
  rw [hd.add continuous_const hb,hd.const] at hz
  have hH := H_ct l.fac.toRegular
  unfold idealPay
  rw [l.mean_pay hA N h ht,l.mean_test hA N h ht r,
    hd.add hi (g := fun μ => k * H M.factor μ) (continuous_const.mul hH),hd.left _ hH,
    add_sub_cancel_right,← mul_add]
  exact mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr ht.2)

theorem Ready.growth_on (l : Ready M tag b) (hΨ : Balanced Ψ)
    (hc : 0 ≤ C) (hp : ∀ j μ p, |inspectAt M Ψ j μ p| ≤ C)
    (Bf : Buffers I k) (hz : δ*n ≤ Iᶜ.card) (r : Precise M tag n N b δ ε Ψ)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (ht' : t = ((grown I).card:ℝ)/(n+1:ℝ))
    (hZ : Restricted M tag Z)
    (hw : ∀ μ ∈ Z, insertion M t μ ≤ c+penaltySum Ψ μ (B M (stage Q k t) μ)) :
    (1-t)*(pinTotal M tag (cold Q k (grown I)) N - pinTotal M tag (cold Q k I) N) ≤
      (1-t)*c + (2+k:ℝ)*ε + losses k n N b C (Fintype.card S) := by
  let P := chance tag (grown I)
  have hc' : Choice P M.routing t := by
    rw [ht',l.routing,← Nat.cast_succ];exact chance_law _ _
  have hid := l.ideal_on (Bf.base_free Q) N hc' ht hΨ (hZ _ _ _ N) hw
  have ha : |1-t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hb := (le_abs_self _).trans (l.bill_bound Bf hΨ hc hp ha N)
  have hm := r.mean l Bf hz ha
  have hs := r.subtract l Bf hz
  have hs' := (mul_le_of_le_one_left (abs_nonneg _) ha).trans hs
  rw [← abs_mul] at hs'
  unfold P at hid
  unfold losses
  linarith [(abs_le.mp hs').1]


omit [NeZero n] [NeZero N] in
theorem Ready.steps_on (l : Ready M tag b) (hΨ : Balanced Ψ)
    (hZ : Restricted M tag Z)
    (hw : ∀ t ∈ Set.Icc (1-η) 1, ∀ μ ∈ Z,
      insertion M t μ ≤ c+penaltySum Ψ μ (B M (stage Q k t) μ))
    (hη : 0 < η) (hδ : 0 < δ) (he : 0 < ε) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∀ h : ℝ, 0 < h →
      ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (N : ℕ) [NeZero N], h*n ≤ (N:ℝ) → (N:ℝ) ≤ α*n →
        GrowthStep M tag n N δ η (c+ε) := by
  obtain ⟨C,hC,hp⟩ := hΨ.bounded M
  let γ := ε*δ/8
  have hg : 0 < γ := by unfold γ;positivity
  obtain ⟨α,hα,h1,hl⟩ := loss_budget k (Fintype.card S) b hC hg
  refine ⟨α,hα,h1,fun h hh => ?_⟩
  have hk : 0 < 2+(k:ℝ) := by positivity
  filter_upwards [l.precise hΨ hδ hh (div_pos hg hk),hl]
    with n hr hs _ N _ hN hN' I hi hz hz'
  have hn : (1:ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hD : 0 < Iᶜ.card := Nat.cast_pos (α := ℝ) |>.mp ((mul_pos hδ (cast_pos n)).trans_le hz)
  obtain ⟨Bf⟩ := buffers_exist hi hD
  let t := ((grown I).card:ℝ)/(n+1:ℝ)
  have ht := level_mem I
  have hx : 1-η ≤ t := by
    have H : 1-t ≤ η := by
      rw [show 1-t = _ from level I,div_le_iff₀ (by positivity)]
      linarith
    linarith
  have lower : δ/2 ≤ 1-t := by
    rw [show 1-t = _ from level I,le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hn hδ.le]
  have hu := l.growth_on hΨ hC hp Bf hz (hr N hN) (t := t) ht rfl hZ (hw t ⟨hx,ht.2⟩)
  rw [mul_div_cancel₀ _ hk.ne'] at hu
  have hv := hs N hN'
  apply le_of_mul_le_mul_left _ ((show 0 < δ/2 by positivity).trans_le lower)
  unfold γ at hu hv
  linarith [mul_le_mul_of_nonneg_right lower he.le,mul_pos he hδ]

variable [NeZero m] [NeZero L]

omit [NeZero n] [NeZero m] [NeZero L] [NeZero N] in
theorem Ready.upper_on (l : Ready M tag b) (hZ : Restricted M tag Z) (hz : IsClosed Z)
    (ho : ∀ μ ∈ Z, B M (stage Q k 1) μ = μ → J M (stage Q k 1) μ ≤ c) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, density M tag n ≤ c+ε := by
  have hq : 0 < ε/4 := by positivity
  obtain ⟨Ψ,hΨ,η,hη,hw⟩ := close_on l.sound hz ho hq
  have hb := l.nn
  have hu : 0 ≤ 8*roof k b + |c| := by positivity
  obtain ⟨θ,hθ,ht,ht'⟩ := thin (show 0 < ε/2 by positivity) hu
  let δ := η*θ/4
  have hδ : 0 < δ := by have := hη.1;unfold δ;positivity
  obtain ⟨α,hα,hα',hv⟩ := l.steps_on hΨ hZ hw hη.1 hδ hq
  let h := α*θ/2
  have hh : 0 < h := by unfold h;positivity
  filter_upwards [eventually_positive,window_sizes k hθ ht hη,ceiling_bounds hh,
    limit_subsample hθ (hv h hh)] with L _ hs hN hs'
  obtain ⟨m,D,hm,hmk,hmL,hml,hmr,hdl,hdr⟩ := hs
  obtain ⟨N,hN,hnl,hnr⟩ := hN
  have hn : (N:ℝ) ≤ α*m := by
    unfold h at hnr
    linarith [mul_le_mul_of_nonneg_left hml hα.le]
  have hNm : N ≤ m := Nat.cast_le.mp (hn.trans (mul_le_of_le_one_left (by positivity) hα'))
  have hy : ∀ n : ℕ, ∀ [NeZero n], m ≤ n → n < L →
      GrowthStep M tag n N δ η (c+ε/4+ε/4) := by
    intro n _ hn' hnL
    have hr : (m:ℝ) ≤ n := Nat.cast_le.mpr hn'
    exact hs' n (hml.trans hr) N
      ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hnL.le) hh.le).trans hnl)
      (hn.trans (mul_le_mul_of_nonneg_left hr hα.le))
  have hz := l.telescoping hmk hmL hNm hδ.le hη.1.le hdl hdr hy
  rw [density,div_le_iff₀ (cast_pos L)]
  refine hz.trans ?_
  have hcost : (m:ℝ)*(8*roof k b + |c|) ≤ ε/2*L :=
    (mul_le_mul_of_nonneg_right hmr hu).trans (by
      linarith [mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg (α := ℝ) L)])
  have hDm : (D:ℝ) ≤ m := Nat.cast_le.mpr (by omega)
  linarith [mul_le_mul_of_nonneg_right hDm hb,
    mul_le_mul_of_nonneg_left (neg_le_abs c) (Nat.cast_nonneg (α := ℝ) m),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) m) he.le]


omit [NeZero n] [NeZero m] [NeZero L] [NeZero N] in
theorem Ready.maximum_on [Nonempty Q] (l : Ready M tag b) (hZ : Restricted M tag Z)
    (hz : IsClosed Z) (hc : Maximum M (stage Q k 1) c) :
    ∃ x ∈ Z, B M (stage Q k 1) x = x ∧ J M (stage Q k 1) x = c := by
  let R := Z ∩ {x | B M (stage Q k 1) x = x}
  have ht := stage_allowed Q k l.ge (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)
  have hr : IsCompact R := (hz.inter (isClosed_eq (l.sound.B_ct ht) continuous_id)).isCompact
  have bound (z : ℝ) (hz' : ∀ x ∈ R, J M (stage Q k 1) x ≤ z) : c ≤ z := by
    by_contra! h
    obtain ⟨n,hn,hu⟩ := (((l.limit hc).eventually
      (lt_mem_nhds (show z+(c-z)/2 < c by linarith))).and
      (l.upper_on hZ hz (c:=z) (fun x hx he => hz' x ⟨hx,he⟩)
        (show 0 < (c-z)/2 by linarith))).exists
    exact (not_lt_of_ge hu) hn
  have hne : R.Nonempty := by
    by_contra he
    linarith [bound (c-1) (fun x hx => False.elim (he ⟨x,hx⟩))]
  obtain ⟨x,hx,hm⟩ := hr.exists_isMaxOn hne (l.sound.J_ct ht).continuousOn
  exact ⟨x,hx.1,hx.2,le_antisymm (hc.le hx.2) (bound _ fun y hy => hm hy)⟩
end
end Sockets
