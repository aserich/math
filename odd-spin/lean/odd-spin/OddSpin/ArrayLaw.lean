module
public import OddSpin.PictureWeights
public import OddSpin.AtomicLaw

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Existence of the conditional arrays on the closed domain

Take the limit for a fixed array size before taking larger arrays.
There is no uniform lower bound on the probability of the conditioning
event as the number of paths increases.
-/
open Set Moment
variable {x : Box forest} {u : ℕ → Record} {m : ℝ} {n l : ℕ}

lemma word_limit (hu : Approaches (fun j => (u j).box) x) (hx : Cube x)
    (hn : 0 < n) (he : Even n) (_hm : m ∈ Ioo (0:ℝ) 1) (b : Names) :
    Tendsto (fun j => given n m b (Tree.raw (u j).box n)) atTop
      (𝓝 (given n m b (Tree.raw x n))) := by
  obtain ⟨i,rfl⟩ := even_degree hn he
  unfold given
  apply Tendsto.div_const
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) (hu i)
  have hi := raw_test (u j).cube (degree i)
  have hj := raw_test hx (degree i)
  rw [Real.dist_eq,←integral_sub (hi.int _) (hj.int _),raw_dist (u j).cube hx]
  exact abs_integral_le_integral_abs.trans (integral_mono_measure Measure.restrict_le_self
    (Eventually.of_forall fun _ => abs_nonneg _) ((hi.sub' hj).abs.int _))

lemma weight_subsequence (u : ℕ → Record) (hl : 0 < l) (hm : m ∈ Ioo (0:ℝ) 1)
    (V : Names) :
    ∃ p : Sample l → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, Tendsto (fun j => (u (φ j)).weights m V i)
        atTop (𝓝 (p i)) := by
  have hn (j : ℕ) (i : Sample l) : 0 ≤ (u j).weights m V i := spinMass_nn .. 
  have ht (j : ℕ) : ∑ i : Sample l, (u j).weights m V i = 1 :=
    spinMass_total _ (levels_of_ordered (u j).grid).ok hm hl V
  let v (j : ℕ) : Sample l → Icc (0:ℝ) 1 :=
    fun i => ⟨(u j).weights m V i,hn j i,
      (Finset.single_le_sum (fun a _ => hn j a) (Finset.mem_univ i)).trans_eq (ht j)⟩
  obtain ⟨q,φ,hφ,hq⟩ := CompactSpace.tendsto_subseq v
  have hv (i) : Tendsto (fun j => (u (φ j)).weights m V i) atTop (𝓝 (q i).val) :=
    (continuous_subtype_val.tendsto _).comp ((tendsto_pi_nhds.mp hq) i)
  refine ⟨fun i => (q i).val,fun i => (q i).property.1,?_,φ,hφ,hv⟩
  have h := tendsto_finsetSum Finset.univ (fun i _ => hv i)
  simp only [ht] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem sample_rows (hx : x ∈ domain) (hm : m ∈ Ioo (0:ℝ) 1) :
    Rows m (Tree.raw x) := by
  obtain ⟨u,hu⟩ := hx.2.2
  intro N hN
  obtain ⟨p,hp,ht,φ,hφ,h⟩ := weight_subsequence u (Nat.mul_pos hN hN) hm (arrayNames N)
  refine ⟨draw p hp ht (unfoldImage (N:=N)),?_⟩
  intro n hn he hle b g k hg hk
  have hl : n ≤ N*N := by nlinarith
  rw [draw_int, given_sample hn hl hm (rename_small b g k) (rename_inj b hk)
    (rename_pat b hg) (raw_meas hx.1 n) (raw_bd hx.1 n)]
  simp only [word_subword]
  have hs := tendsto_finsetSum Finset.univ (fun i _ =>
    (h i).mul_const (subword (rename b g k) n i))
  simp only [read_weights _ b hn he hl hm (rename_small b g k) (rename_inj b hk)
    (rename_pat b hg)] at hs
  exact tendsto_nhds_unique hs ((word_limit hu hx.1 hn he hm (labels b)).comp hφ.tendsto_atTop)

theorem project_mark (hx : x ∈ domain) (hm : m ∈ Ioo (0:ℝ) 1) :
    ∃ z : Directing, Same (proj (forestCut m) m x) (symmetric m z) :=
  compress hm hx.1 (sample_rows hx hm)


end
end OddSpin.Layer
