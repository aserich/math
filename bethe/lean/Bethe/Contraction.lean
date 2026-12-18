module
public import Bethe.InfiniteBP

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T : Tree} {c W L s t : ℝ} {d k r n : ℕ} {x y : T.V → ℝ}

variable {u p : T.V → ℕ → ℝ} {a b : T.V → ℝ}


theorem Nonneg.receive (h : T.Nonneg u) (hc : 0 < c) : T.Nonneg (T.receive c u) := by
  filter_upwards [T.ae_move h] with v hv i hi
  exact g_nn hc (T.hw v i) (hv i hi _ (T.incidence v i hi))

theorem Nonneg.base (h : T.Nonneg u) (hu : T.Solves c b u) (hc : 0 < c) :
    ∀ᵐ v ∂T.μ, ∀ i ∈ T.ports v, b v ≤ u v i := by
  filter_upwards [hu.eqn,h.receive hc] with v hv hr i hi
  rw [hv _ hi,update]
  exact le_add_of_nonneg_right (sum_nonneg fun j hj => hr j (mem_of_mem_erase hj))

theorem Nonneg.total (h : T.Nonneg u) (hc : 0 < c) (b : T.V → ℝ) :
    b ≤ᵐ[T.μ] T.total c b u := by
  filter_upwards [h.receive hc] with v hv
  exact le_add_of_nonneg_right (sum_nonneg hv)

theorem Solves.ratio (hp : T.Solves c a p) (hu : T.Solves c b u) (hb : ∀ v, 0 ≤ b v)
    (ha : a ≤ b) (hL : 0 ≤ L)
    (hg : ∀ᵐ v ∂T.μ, ∀ i ∈ T.ports v, T.receive c p v i ≤ exp L * T.receive c u v i) :
    ∀ᵐ v ∂T.μ, ∀ i ∈ T.ports v, p v i ≤ exp L * u v i := by
  filter_upwards [hp.eqn,hu.eqn,hg] with v h1 h2 h3 i hi
  rw [h1 _ hi,h2 _ hi,update,update]
  exact (add_le_add (ha v) le_rfl).trans (bunch _ (hb v) hL fun j hj => h3 j (mem_of_mem_erase hj))

theorem Solves.spread (hp : T.Solves c a p) (hu : T.Solves c b u) (hn : T.Nonneg u)
    (hc : 0 < c) (hc1 : c ≤ 1) (hW : T.Bounded W) (ha : a ≤ b)
    (ht : 0 < t) (ht' : t ≤ 1) (hb : ∀ v, t ≤ b v) (k : ℕ) :
    ∀ᵐ v ∂T.μ, ∀ i ∈ T.ports v, p v i ≤ exp (Bethe.spread c W t k) * u v i := by
  induction k with
  | zero =>
    rw [spread_zero]
    apply hp.ratio hu (fun v => ht.le.trans (hb _)) ha (initial_pos hW.1 ht).le
    filter_upwards [T.ae_move (hn.base hu hc)] with v hv i hi
    exact g_first hc hc1 (T.hw v i) (hW.2.2 v i) ht ht'
      ((hb _).trans (hv i hi _ (T.incidence _ _ hi))) _
  | succ k ih =>
    apply hp.ratio hu (fun v => ht.le.trans (hb _)) ha (spread_pos c hW.1 ht _).le
    filter_upwards [T.ae_move (hn.base hu hc),T.ae_move ih] with v hv hh i hi
    rw [spread_succ]
    exact g_contract hc hc1 (T.hw v i) (hW.2.2 v i) ht ht'
      ((hb _).trans (hv i hi _ (T.incidence _ _ hi))) (spread_pos c hW.1 ht _).le
      (hh i hi _ (T.incidence _ _ hi))

theorem Solves.compare (hp : T.Solves c a p) (hu : T.Solves c b u) (hn : T.Nonneg u)
    (hc : 0 < c) (hc1 : c ≤ 1) (hW : T.Bounded W) (ha : a ≤ b)
    (ht : 0 < t) (hb : ∀ v, t ≤ b v) : T.Below p u := by
  have hs : 0 < min t 1 := lt_min ht one_pos
  filter_upwards [ae_all_iff.mpr (hp.spread hu hn hc hc1 hW ha hs (min_le_right _ _)
    (fun v => (min_le_left _ _).trans (hb v)))] with v hv i hi
  have h := ge_of_tendsto (((continuous_exp.tendsto _).comp (spread_limit c hW.1 hs)).mul_const (u v i))
    (Eventually.of_forall fun k => hv k i hi)
  simpa only [exp_zero,one_mul] using h

theorem positive_unique (hp : T.Solves c b p) (hu : T.Solves c b u)
    (hp' : T.Nonneg p) (hu' : T.Nonneg u) (hc : 0 < c) (hc1 : c ≤ 1)
    (hW : T.Bounded W) (ht : 0 < t) (hb : ∀ v, t ≤ b v) :
    ∀ᵐ v ∂T.μ, ∀ i ∈ T.ports v, p v i = u v i := by
  filter_upwards [hp.compare hu hu' hc hc1 hW le_rfl ht hb,hu.compare hp hp' hc hc1 hW le_rfl ht hb]
    with v h1 h2 i hi
  exact (h1 _ hi).antisymm (h2 _ hi)

theorem Trial.msg_tendsto {X : ℕ → T.V → ℝ} (hx : T.Trial c x) (hc : 0 < c)
    (hX : ∀ n, T.Trial c (X n)) (hl : ∀ᵐ v ∂T.μ, Tendsto (fun n => X n v) atTop (𝓝 (x v)))
    (hi : ∀ᵐ v ∂T.μ, x v < 1) :
    ∀ᵐ v ∂T.μ, ∀ i ∈ T.ports v, Tendsto (fun n => T.msg c (X n) v i) atTop (𝓝 (T.msg c x v i)) := by
  filter_upwards [hl,T.ae_move hl,hi] with v hv hu h i he
  have hs := tendsto_send hc (T.hw v i) (hx.unit hc v) (hx.unit hc _) tendsto_const_nhds hv (hu i he)
    (Eventually.of_forall fun n => ⟨T.hw v i,(hX n).unit hc _,(hX n).unit hc _⟩)
  obtain ⟨h0,h1⟩ := (send_fit hc (T.hw v i) (hx.unit hc v) (hx.unit hc (T.move v i))).send_inner
    hc (T.hw _ _) ((hx.ok v).pos hc) h
  have ht := sub_pos.mpr h1
  exact ((hs.const_mul c).div (hs.const_sub 1) ht.ne').log (by positivity)

end
end Bethe.Tree
