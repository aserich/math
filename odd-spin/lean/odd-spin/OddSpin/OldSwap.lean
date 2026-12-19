module
public import OddSpin.LastSwap

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
namespace OddSpin.Tree
noncomputable section
open Replica

/-! # Extending a relabeling by the identity on the newest leaf -/

open Equiv

variable {n : ℕ} {T V A : Shape} {σ : Perm ℕ}

lemma Within.inv (h : Within n σ) : Within n σ.symm := by
  intro i; simpa using (h (σ.symm i)).symm

lemma Within.sum (h : Within n σ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range n, f (σ i) = ∑ i ∈ Finset.range n, f i :=
  Finset.sum_bij' (fun i _ => σ i) (fun i _ => σ.symm i)
    (fun _ hi => Finset.mem_range.mpr (h.fn _ (Finset.mem_range.mp hi)))
    (fun _ hi => Finset.mem_range.mpr (h.inv.fn _ (Finset.mem_range.mp hi)))
    (fun _ _ => σ.symm_apply_apply _) (fun _ _ => σ.apply_symm_apply _) (fun _ _ => rfl)

lemma Within.ball (h : Within n σ) (T : Shape) {j : ℕ} (hj : j < n) (t : ℝ) :
    Tree.ball n (pick n σ T) j t = Tree.ball n T (σ j) t := by
  rw [Tree.ball,Tree.ball,← h.sum (fun i => yes (t ≤ T i (σ j)))]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [pick_at (Finset.mem_range.mp hi) hj]

lemma Within.extend (h : Within n σ) (he : σ n = n) : Within (n+1) σ := by
  intro i
  rw [Nat.lt_succ_iff, Nat.lt_succ_iff,le_iff_lt_or_eq,le_iff_lt_or_eq,h i]
  exact or_congr Iff.rfl ⟨fun hi => σ.injective (hi.trans he.symm),fun hi => hi.symm ▸ he⟩

lemma pull_fresh (h : Within n σ) (he : σ n = n) (hT : Valid n T)
    (B : Levels) (hb : ∀ i < n, B i ∈ Icc (0:ℝ) 1) (hn : 0 < n) :
    fresh n T (fun V => yes (hit n B (pick (n+1) σ V) n)) =
      fresh n (pick n σ T) (fun V => yes (hit n B V n)) := by
  obtain ⟨j,hj⟩ := peak hn B
  have hs (i : ℕ) (u : ℝ) : Agrees n (pick n σ T) (pick (n+1) σ (add T n i u)) := by
    intro a ha b hg
    rw [pick_at ha hg,pick_at (Nat.lt_succ_of_lt ha) (Nat.lt_succ_of_lt hg),
      add_old (h.fn _ ha).ne (h.fn _ hg).ne]
  rw [fresh_single (hT.pick_valid h.fn) hj (hb j hj.1),weight,h.ball T hj.1,← fresh_ball hT
    (h.fn _ hj.1) (hb _ hj.1),← fresh_scale]
  refine fresh_congr fun i _ u hu => ?_
  rw [hit_peak ((hT.add_valid i hu).pick_valid (h.extend he).fn) (hs i u) hj,
    pick_at (by omega : n<n+1) (Nat.lt_succ_of_lt hj.1),he,yes_and]

lemma pull_above (h : Within n σ) (he : σ n = n) (hT : Valid n T)
    (hA : Boxed (n+1) A) (hn : 0 < n) :
    fresh n T (fun V => yes (above (n+1) A (pick (n+1) σ V))) =
      fresh n (pick n σ T) (fun V => yes (above (n+1) A V)) := by
  have hB : ∀ i < n, targets A n i ∈ Icc (0:ℝ) 1 := fun i hi =>
    hA.target (Nat.lt_succ_self _) (Nat.lt_succ_of_lt hi)
  have ha := (hA n (Nat.lt_succ_self _) n (Nat.lt_succ_self _)).2
  have h₁ : fresh n T (fun V => yes (above (n+1) A (pick (n+1) σ V))) =
      fresh n T (fun V => yes (above n A (pick n σ T)) *
        yes (hit n (targets A n) (pick (n+1) σ V) n)) := by
    refine fresh_congr fun i _ u hu => ?_
    have hs : Agrees n (pick n σ T) (pick (n+1) σ (add T n i u)) := by
      intro a ha b hg
      rw [pick_at ha hg,pick_at (Nat.lt_succ_of_lt ha) (Nat.lt_succ_of_lt hg),
        add_old (h.fn _ ha).ne (h.fn _ hg).ne]
    rw [above_succ ((hT.add_valid i hu).pick_valid (h.extend he).fn)
      (Nat.lt_succ_self _) ha,← above_congr hs,yes_and]
    rfl
  rw [h₁,fresh_scale,pull_fresh h he hT _ hB hn,← fresh_scale]
  refine fresh_congr fun i _ u hu => ?_
  rw [above_succ ((hT.pick_valid h.fn).add_valid i hu) (Nat.lt_succ_self _) ha,yes_and,
    ← above_congr (add_agrees le_rfl)]
  rfl

theorem Correct.up (h : Within n σ) (he : σ n = n) (hn : 0 < n) (hc : Correct n n σ) :
    Correct (n+1) (n+1) σ := by
  apply correct_of_above (h.extend he).fn
  intro A hA
  have hm : Measurable (fun V => yes (above (n+1) A (pick (n+1) σ V))) :=
    (above_meas _ _).comp (pick_meas _ _)
  rw [grow_integral hn hm (fun _ => yes_bd _),grow_integral hn (above_meas _ _) (fun _ => yes_bd _)]
  have hf := (fresh_meas n (above_meas (n+1) A)).aestronglyMeasurable
    (μ:=(law n).map (pick n σ))
  have hmap := integral_map (pick_meas n σ).aemeasurable hf
  rw [hc.map_eq] at hmap
  rw [hmap]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [valid_ae n] with T ht using pull_above h he ht hA hn

theorem adjacent (j : ℕ) (hj : j+1<n) : Correct n n (swap j (j+1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|h
    · exact last_swap _
    exact (ih h).up (within_swap (by omega) h)
      (swap_apply_of_ne_of_ne (by omega) (by omega)) (by omega)

end
end OddSpin.Tree
