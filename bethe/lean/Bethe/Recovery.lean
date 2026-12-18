module
public import Bethe.Tails

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T : Tree} {c W L s t : ℝ} {d k r n : ℕ} {x y : T.V → ℝ}

variable {D : ℕ → ℕ} {X : ℕ → T.V → ℝ}


def bias (n : ℕ) : ℝ := (1/2:ℝ)^n

theorem bias_pos (n : ℕ) : 0 < bias n := by unfold bias;positivity
theorem bias_le (n : ℕ) : bias n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
theorem bias_succ (n : ℕ) : bias (n+1) = bias n/2 := by unfold bias;rw [pow_succ];ring
theorem bias_lim : Tendsto bias atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
theorem bias_sum : Summable bias := summable_geometric_of_lt_one (by norm_num) (by norm_num)

def tilted (T : Tree) (n d : ℕ) := (T.field (bias n) (bias_pos n).le).cut d

theorem tilted_bounded (hW : T.Bounded W) (n d : ℕ) : (T.tilted n d).Bounded (W+bias n) :=
  T.field_bounded hW (bias_pos n).le

theorem tilted_cap (T : Tree) (n d : ℕ) : (T.tilted n d).Cap d :=
  (T.field _ (bias_pos n).le).cut_cap d

/-- The cutoff grows fast enough that the loss in the unperturbed
objective is quadratic in the vanishing common field. -/
structure Schedule (T : Tree) (c : ℝ) (D : ℕ → ℕ) : Prop where
  grows : StrictMono D
  gap : ∀ n, (T.cut (D n)).best c ≤ T.optimum c + (bias n)^2

theorem schedule_exists (hc : 0 < c) (hW : T.Bounded W) :
    ∃ D, T.Schedule c D := by
  have h (n : ℕ) : ∀ᶠ d in atTop, (T.cut d).best c ≤ T.optimum c + (bias n)^2 :=
    ((optimum_limit hc hW).eventually (gt_mem_nhds (lt_add_of_pos_right _ (sq_pos_of_pos (bias_pos n))))).mono
      fun _ h => h.le
  choose g hg using fun n => eventually_atTop.1 (h n)
  let D (n : ℕ) := n + (range (n+1)).sup g
  refine ⟨D,strictMono_nat_of_lt_succ (fun n => ?_),fun n => hg n _ ?_⟩
  · exact Nat.add_lt_add_of_lt_of_le (Nat.lt_succ_self n) (Finset.sup_mono (range_mono (by omega)))
  exact (le_sup (f:=g) (mem_range.mpr (Nat.lt_succ_self _))).trans (Nat.le_add_left ..)

theorem Schedule.same {S : Tree} (h : T.Schedule c D) (hc : 0 < c) (hW : T.Bounded W)
    (hs : S.Bounded W) (he : T.Same S) : S.Schedule c D := by
  refine ⟨h.grows,fun n => ?_⟩
  rw [← he.best_cut hc hW hs,← he.optimum hc hW hs]
  exact h.gap n

structure Recovery (T : Tree) (c : ℝ) (D : ℕ → ℕ) (X : ℕ → T.V → ℝ) : Prop where
  sched : T.Schedule c D
  trial : ∀ n, T.Trial c (X n)
  near : ∀ n, (T.tilted n (D n)).best c ≤ (T.tilted n (D n)).value c (X n) + (bias n)^2

namespace Recovery

theorem raw (H : T.Recovery c D X) (hc : 0 < c) (hW : T.Bounded W) (n : ℕ) :
    (T.cut (D n)).best c ≤ (T.cut (D n)).value c (X n) + 2*bias n := by
  have hr := H.near n
  unfold tilted at hr
  rw [(H.trial n).cut_field hc hW] at hr
  refine best_le hc fun z hz => ?_
  have ht : T.Trial c z := ⟨hz.meas,hz.ok⟩
  have h := ((ht.field (bias_pos n).le).cut (D n)).le hc (tilted_bounded hW n (D n))
    (T.tilted_cap n (D n)).finite
  rw [ht.cut_field hc hW] at h
  nlinarith only [h,hr,mul_nonneg (bias_pos n).le (ht.mean_nn hc),
    mul_le_mul_of_nonneg_left ((H.trial n).mean_le hc) (bias_pos n).le,
    mul_le_of_le_one_left (bias_pos n).le (bias_le n)]

/-- Sorting at the smaller cutoff keeps the loss summable, even when
the mean degree is infinite. -/
theorem block_bound (H : T.Recovery c D X) (hc : 0 < c) (hW : T.Bounded W) (n k : ℕ) :
    T.optimum c - 4*bias n ≤ (T.cut (D n)).value c (block (T:=T) X n k) := by
  induction k generalizing n with
  | zero =>
    rw [block_zero]
    linarith only [optimum_le hc hW (D n),H.raw hc hW n,bias_pos n]
  | succ k ih =>
    have hz := block_trial H.trial (n+1) k
    have h1 := hz.cut_le hc hW (H.sched.grows.monotone (Nat.le_succ n))
    have h2 := (ih (n+1)).trans h1
    rw [bias_succ] at h2
    have h3 := ((H.trial n).cut (D n)).sort (hz.cut _) hc (T.cut_bounded hW _) (T.cut_cap _).finite
    have h4 := (((H.trial n).minimum hz).cut (D n)).le hc (T.cut_bounded hW _) (T.cut_cap _).finite
    rw [block_succ]
    linarith! only [h2,h3,h4,H.raw hc hW n]

theorem wins (H : T.Recovery c D X) (hc : 0 < c) (hW : T.Bounded W) :
    T.Wins c (upper (T:=T) X) := by
  have hu := upper_trial H.trial
  refine ⟨hu,fun d => ?_⟩
  have hh := value_limit hc (T.cut_bounded hW d) (T.cut_cap d)
    (fun n => (tops_trial H.trial n).cut d) (hu.cut d) (Eventually.of_forall (tops_lim (T:=T) H.trial))
  have hh' : Tendsto (fun n => T.optimum c - 4*bias n) atTop (𝓝 (T.optimum c)) := by
    simpa using tendsto_const_nhds (x:=T.optimum c) |>.sub (bias_lim.const_mul 4)
  refine le_of_tendsto_of_tendsto hh' hh ?_
  filter_upwards [eventually_ge_atTop d] with n hn
  have ht := value_limit hc (T.cut_bounded hW d) (T.cut_cap d)
    (fun k => (block_trial H.trial n k).cut d) ((tops_trial H.trial n).cut d)
    (Eventually.of_forall (block_lim (T:=T) H.trial n))
  exact ge_of_tendsto ht (Eventually.of_forall fun k =>
    (H.block_bound hc hW n k).trans ((block_trial H.trial n k).cut_le hc hW
      (hn.trans (H.sched.grows.id_le n))))

end Recovery
end
end Bethe.Tree
