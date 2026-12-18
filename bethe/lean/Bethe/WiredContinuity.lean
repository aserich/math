module
public import Bethe.PointwiseMessages

@[expose] public section
namespace Bethe.Net
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W}
variable {r i j k : ℕ} {u z : ℕ → ℕ → ℝ} {s t δ : ℝ}

theorem highest_le (hc : 0 < c) (ht : 0 ≤ t) (a : Net c W) (n i j : ℕ) :
    a.highest t i j ≤ a.wired t n i j :=
  ciInf_le ⟨0,by rintro _ ⟨m,rfl⟩;exact wired_nn hc ht a m i j⟩ n

theorem wired_continuous (hc : 0 < c) (a : Net c W) (n i j : ℕ) :
    Continuous (fun t => a.wired t n i j) := by
  induction n generalizing i j with
  | zero =>
    simp only [wired]; fun_prop
  | succ n ih =>
    rw [continuous_iff_continuousAt]
    intro t
    simp only [wired]
    exact (continuousAt_const.add continuousAt_id).add (tendsto_finsetSum _
      fun k _ => g_tendsto hc (a.hw _ _).1 (ih k i).continuousAt tendsto_const_nhds)

/-- Continuity from above holds pointwise even at a discontinuity
of the least solution. No bounded-degree assumption is used. -/
theorem highest_from_above (hc : 0 < c) (ht : 0 ≤ t) (a : Net c W) (i j : ℕ)
    (hj : j ∈ a.near i) : Tendsto (fun s => a.highest s i j) (𝓝[≥] t) (𝓝 (a.highest t i j)) := by
  refine tendsto_order.mpr ⟨fun y hy => ?_,fun y hy => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact hy.trans_le ((highest_solves hc ht a i).1.dominated hc (ht.trans hs)
      hs Relation.ReflTransGen.refl hj)
  obtain ⟨n,hn⟩ := ((wired_limit hc ht a i j).eventually (gt_mem_nhds hy)).exists
  have hh := (wired_continuous hc a n i j).continuousAt (x:=t)
  filter_upwards [self_mem_nhdsWithin,((hh.tendsto.mono_left nhdsWithin_le_nhds).eventually
    (gt_mem_nhds hn))] with s hs he
  exact (highest_le hc (ht.trans hs) a n i j).trans_lt he

def atWired (a : Net c W) (t : ℝ) (i : ℕ) :=
  spin c (a.b i + t + ∑ j ∈ a.near i, g c (a.w i j) (a.highest t j i))

theorem atWired_allowed (hc : 0 < c) (ht : 0 ≤ t) (a : Net c W) (i : ℕ) :
    Allowed c (a.atWired t i) :=
  spin_allowed hc (add_nonneg (add_nonneg (a.hb i).1 ht) (sum_nonneg
    (fun j _ => g_nn hc (a.hw _ _).1 (highest_nn hc ht a j i))))

theorem atWired_limit (hc : 0 < c) (ht : 0 ≤ t) (a : Net c W) (i : ℕ) :
    Tendsto (fun s => a.atWired s i) (𝓝[≥] t) (𝓝 (a.atWired t i)) := by
  unfold atWired
  refine ((spin_diff hc _).continuousAt.tendsto).comp
    ((Tendsto.const_add (a.b i) (show Tendsto (fun s : ℝ => s) (𝓝[≥] t) (𝓝 t) from
        tendsto_id.mono_left nhdsWithin_le_nhds)).add (tendsto_finsetSum _ fun j hj => ?_))
  exact g_tendsto hc (a.hw _ _).1 (highest_from_above hc ht a j i (a.sym _ _ hj)) tendsto_const_nhds

theorem mwired (t : ℝ) (n i j : ℕ) :
    Measurable fun a : Net c W => a.wired t n i j := by
  have h : Measurable fun a : Net c W => (a.near i).erase j :=
    meas_discrete (fun s : Finset ℕ => s.erase j) (mnear i)
  induction n generalizing i j with
  | zero =>
    simp only [wired]
    exact ((mb i).add_const t).add (meas_sum h fun k => ((mw i k).const_add 1).log)
  | succ n ih =>
    simp only [wired]
    refine ((mb i).add_const t).add (meas_sum h fun k => ?_)
    have he := (ih k i (meas_discrete (fun s : Finset ℕ => s.erase i) (mnear k))).exp
    exact ((((mw i k).const_add 1).mul he).add_const c |>.div
      ((he.add_const c).add (mw i k))).log

theorem mhighest (t : ℝ) (i j : ℕ) :
    Measurable fun a : Net c W => a.highest t i j := Measurable.iInf (fun n => mwired t n i j)

theorem matWired (t : ℝ) (i : ℕ) :
    Measurable fun a : Net c W => a.atWired t i := by
  have hh : Measurable fun a : Net c W =>
      a.b i + t + ∑ j ∈ a.near i, g c (a.w i j) (a.highest t j i) := by
    refine ((mb i).add_const t).add (meas_sum (mnear i) fun j => ?_)
    have he := (mhighest (c:=c) (W:=W) t j i).exp
    exact ((((mw i j).const_add 1).mul he).add_const c |>.div
      ((he.add_const c).add (mw i j))).log
  exact hh.exp.div (hh.exp.add_const c)

end
end Bethe.Net
