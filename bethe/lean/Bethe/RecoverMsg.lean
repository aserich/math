module
public import Bethe.ThinLimit

@[expose] public section
namespace Bethe.Tree.Timing
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T : Tree} {N n m r i j R s d k : ℕ} {v : T.V}
    {a b c W t δ ε p q : ℝ} (L : T.Timing)

theorem win_limit (hr : L.Regular) (hc : 0 < c) (hW : T.Bounded W) (hf : T.FiniteMean)
    {p : ℕ → ℝ} (hp : Tendsto p atTop (𝓝 0)) (hm : Antitone p) (N : ℕ) :
    ∀ᵐ v ∂T.μ, Tendsto (fun n => (L.stage N (p n)).win c W v) atTop (𝓝 (T.selector c v)) := by
  let A (n) := L.stage N (p n)
  let X (n) := (A n).win c W
  let x (v) := ⨅ n, X n v
  have ht (n) : T.Trial c (X n) := (A n).win_trial hc hW
  have hb (v) : BddBelow (Set.range fun n => X n v) :=
    ⟨floorProb c,by rintro _ ⟨n,rfl⟩;exact ((ht n).ok v).1⟩
  have hx : T.Trial c x :=
    ⟨Measurable.iInf (fun n => (ht n).meas),fun v =>
      ⟨le_ciInf (fun n => ((ht n).ok v).1),(ciInf_le (hb v) 0).trans ((ht 0).ok v).2⟩⟩
  have he : ∀ᵐ v ∂T.μ, Tendsto (fun n => X n v) atTop (𝓝 (x v)) := by
    have hh (n) : X (n+1) ≤ᵐ[T.μ] X n := Omit.greater (L.ordered N (hm (Nat.le_succ n)))
      hc hW hf ((A (n+1)).win_max hc hW).1 ((A n).win_max hc hW)
    filter_upwards [ae_all_iff.mpr hh] with v hv
    exact tendsto_atTop_ciInf (antitone_nat_of_succ_le hv) (hb v)
  have hg := selector_greatest hc hW
  have hg' : T.Wins c x := by
    refine ⟨hx,(hx.achieves_iff hc hW hf).mpr ?_⟩
    rw [← hg.1.value hc hW hf]
    refine le_of_tendsto_of_tendsto
      (L.value_limit hr hc hW hf hp N (fun _ => hg.1.1) hg.1.1
        (Eventually.of_forall fun _ => tendsto_const_nhds))
      (L.value_limit hr hc hW hf hp N ht hx he) (Eventually.of_forall fun n => ?_)
    exact (((A n).trial hg.1.1 W).le hc ((A n).bounded hW c) ((A n).finite hf _ _)).trans_eq
      (((A n).win_max hc hW).1.best hc ((A n).bounded hW c) ((A n).finite hf _ _)).symm
  have hl (n) : T.selector c ≤ᵐ[T.μ] X n := (A n).win_dominates hc hW hf
  filter_upwards [ae_all_iff.mpr hl,hg.2 _ hg',he] with v hv hv' h
  have hx' : x v = T.selector c v := le_antisymm hv' (le_ciInf hv)
  rw [← hx']
  exact h

theorem message_limit (hr : L.Regular) (hc : 0 < c) (hW : T.Bounded W) (hf : T.FiniteMean)
    {p : ℕ → ℝ} (hp : Tendsto p atTop (𝓝 0)) (hm : Antitone p) (N : ℕ) :
    ∀ᵐ v ∂T.μ, ∀ i ∈ T.ports v, Tendsto (fun n => (L.stage N (p n)).message c W v i)
      atTop (𝓝 (T.msg c (T.selector c) v i)) := by
  have h := (selector_greatest hc hW).1
  have hi := (h.stationary hc hW hf).interior hc
  have ht := h.1.msg_tendsto hc (fun n => (L.stage N (p n)).win_trial hc hW)
    (L.win_limit hr hc hW hf hp hm N) (hi.mono fun _ he => he.2)
  filter_upwards [ht,L.late hr hp N] with v hv he i hi'
  exact (hv i hi').congr' ((he i hi').mono fun _ h => (ite_eq_right h).symm)

theorem windows (hr : L.Regular) (hc : 0 < c) (hW : T.Bounded W) (hf : T.FiniteMean) (N : ℕ) :
    ∃ p q : ℕ → ℝ, (∀ n, 0 < p n ∧ p n < q n ∧ q n ≤ 1) ∧ Tendsto p atTop (𝓝 0) ∧
      (∀ n, (L.stage N (p n)).drift (L.stage N (q n)) c W ≤ (q n-p n)*bias n) ∧
      ∀ᵐ v ∂T.μ, ∀ i ∈ T.ports v, Tendsto (fun n => (L.stage N (p n)).message c W v i)
        atTop (𝓝 (T.msg c (T.selector c) v i)) := by
  choose p q hh using fun n => L.small_drift hr hc hW hf (bias_pos (n+1)) (bias_pos n) N
  have hu (n) : q n ≤ bias n := by linarith only [(hh n).2.2.1,bias_succ n]
  have hl (n) := (bias_pos (n+1)).trans_le (hh n).1
  have hm : Antitone p := antitone_nat_of_succ_le fun n =>
    (hh (n+1)).2.1.le.trans ((hu (n+1)).trans (hh n).1)
  have hp := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds bias_lim
    (fun n => (hl n).le) (fun n => (hh n).2.1.le.trans (hu n))
  exact ⟨p,q,fun n => ⟨hl n,(hh n).2.1,(hu n).trans (bias_le n)⟩,hp,
    fun n => (hh n).2.2.2,L.message_limit hr hc hW hf hp hm N⟩

end
end Bethe.Tree.Timing
