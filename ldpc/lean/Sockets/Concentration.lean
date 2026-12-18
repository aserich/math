module
public import Sockets.Scale

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} {n k m d N j l : ℕ} {a b C c t δ ε : ℝ}
  {tag : Fin k → Y} {i u : Fin k} {r z : Fin n} {D E : Fin k → Rate Q}
variable [Fintype S] {M : Model S Q k} {A A' : Sheet Q k n} {e σ τ : Design n tag}
  {K L : Rate (Config S n)} {p : Dist S} {q : Dist (Config S n)}
variable [DecidableEq Y]
variable [Fintype Q] {hA : (free A).Nonempty} {R : Rate Q} {f : Dist Q → ℝ}
  {μ ν : Fin k → Trial Q}
variable {h : ℝ} {W : Rate (Config Q k)}

def edgeError (W : Rate (Config Q k)) (z : PairLaw Q k) := H W z.2 - H W z.1

theorem edge_control (l : Block W b) (he : 0 < ε) :
    ∃ η > 0, ∀ U : Eval (PairLaw Q k), Mean U →
      (∀ i R, Block R b → U (gap i R) ≤ η) → U (edgeError W) ≤ ε := by
  let P (f : PairLaw Q k → ℝ) := ∃ i R, Block R b ∧ f = gap i R
  have hc : Continuous (edgeError W) :=
    ((H_ct l.toRegular).comp continuous_snd).sub ((H_ct l.toRegular).comp continuous_fst)
  suffices hh : ∀ z, 0 < edgeError W z → ∃ f, P f ∧ Continuous f ∧ (∀ y, 0 ≤ f y) ∧ 0 < f z by
    obtain ⟨η,hη,h⟩ := control hc P hh he
    refine ⟨η,hη,fun U r s => h U r ?_⟩
    rintro f ⟨i,R,hr,rfl⟩
    exact s i R hr
  intro z hz
  have hv : ∃ i R, Block R b ∧ 0 < gap i R z := by
    by_contra! h
    have hu := H_change l.toChan z.2 z.1 (fun _ => 0) fun i u => by
      have hh := h i _ (l.slice u i)
      rw [gap,abs_nonpos_iff,sub_eq_zero] at hh
      rw [hh,add_zero]
    simp only [sum_const_zero,add_zero] at hu
    exact (sub_pos.mp hz).not_ge hu
  obtain ⟨i,R,hR,hr⟩ := hv
  have ct := av_ct hR.gain_ct
  exact ⟨_,⟨i,R,hR,rfl⟩,((ct.comp ((continuous_apply i).comp continuous_fst)).sub
    (ct.comp ((continuous_apply i).comp continuous_snd))).abs,fun _ => abs_nonneg _,hr⟩

variable [Nonempty S]

theorem Ready.gap_estimate [NeZero n] [NeZero N] [NeZero l] (r : Ready M tag b)
    (v : Legal A b) (hc : ∀ x ∈ Set.Icc 0 (roof k b), phi x ≤ C)
    (hd : 0 < δ) (hs : δ*n ≤ (free A).card) (hn : N ≤ n) (hl : l ≤ n)
    (ha : concentrationError (n*logBudget k b) C N l ≤ (δ / (k+1))*ε)
    (hA : (free A).Nonempty) (i : Fin k) (s : Block R b) (he : 0 ≤ ε) :
    couple M tag hA N (gap i R) ≤ ε := by
  let : NeZero k := NeZero.of_pos i.pos
  have hx := r.sample_fluctuation v (focus_block s A tag i) hc hn hl
  rw [focus_error M hA s] at hx
  have hy := fraction_lower hs tag i
  exact le_of_mul_le_mul_left ((hx.trans ha).trans (mul_le_mul_of_nonneg_right hy he))
    ((by positivity : 0 < δ / (k+1)).trans_le hy)

theorem Ready.edge_concentrates (r : Ready M tag b) (hd : 0 < δ) (hh : 0 < h) (he : 0 < ε)
    (hC : 0 ≤ C) (hc : ∀ x ∈ Set.Icc 0 (roof k b), phi x ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (N : ℕ) [NeZero N], h*n ≤ (N:ℝ) → N ≤ n →
      ∀ A : Sheet Q k n, Legal A b → δ*n ≤ (free A).card →
        ∀ hA : (free A).Nonempty, couple M tag hA N (edgeError M.factor) ≤ ε := by
  obtain ⟨η,hη,hv⟩ := edge_control r.fac he
  have hy := probes_small hh (show 0 < (δ/(k+1))*η by positivity) hC (logBudget k b)
  filter_upwards [hy] with n hu _ N _ hN hn A v hs hA
  obtain ⟨l,hl,hln,hq⟩ := hu
  exact hv _ (couple_mean _ _ _ _) fun i _ s =>
    r.gap_estimate v hc hd hs hn hln (hq N hN) hA i s hη.le

def rowBenchmark [NeZero n] (M : Model S Q k) (tag : Fin k → Y) (hA : (free A).Nonempty)
    (N : ℕ) (g : (Fin k → Trial Q) → ℝ) :=
  (wireLaw n tag).E fun e => av (netLaw M A e N) fun q => g (population M hA e q)

theorem coupled_edge [NeZero n] [NeZero N] (l : Block W b) (M : Model S Q k)
    (tag : Fin k → Y) (hA : (free A).Nonempty) :
    couple M tag hA N (edgeError W) = grid N (fun j => H W (meanLaw M tag hA j)) -
      rowBenchmark M tag hA N (H W) := by
  have hv (e : Design n tag) : Continuous fun q => H W (population M hA e q) :=
    (H_ct l.toRegular).comp (population_ct M hA e)
  have he (e : Design n tag) :
      av (netLaw M A e N) (fun q => H W (population M hA e q)) =
      grid N (fun j => av (lawAt M A e j) (fun q => H W (population M hA e q))) :=
    av_gridLaw _ _ _ (hv e)
  have hx (e : Design n tag) (j) :
      av (lawAt M A e j) (fun q => edgeError W (population M hA e q,meanLaw M tag hA j)) =
      H W (meanLaw M tag hA j) - av (lawAt M A e j) (fun q => H W (population M hA e q)) :=
    (av_sub (lawAt M A e j) (continuous_const (y := H W (meanLaw M tag hA j))) (hv e)).trans (by rw [av_const])
  simp only [couple,hx,Dist.sub,Dist.const,grid_sub,rowBenchmark,he]
  rw [uni_grid (wireLaw n tag) N (fun e j => av (lawAt M A e j)
    (fun q => H W (population M hA e q)))]

theorem Ready.mean_edge [NeZero n] [NeZero N] (r : Ready M tag b) (v : Legal A b)
    (p : Dist Q) (hA : (free A).Nonempty)
    (he : couple M tag hA N (edgeError M.factor) ≤ ε) :
    H M.factor (gridVec p N (meanLaw M tag hA)) ≤
      rowBenchmark M tag hA N (H M.factor) + ε := by
  rw [coupled_edge r.fac] at he
  exact (grid_H r.fac.toChan p (r.mean_grows v hA) N).trans (sub_le_iff_le_add'.mp he)
end
end Sockets

