module
public import Optimizers.Reach

@[expose] public section
namespace Selection.Optimizers
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L K : Rate Q} {μ ν : Trial Q} {v : Q → ℝ}
variable {N m : ℕ} {h δ s ε T z r opt : ℝ} {Ψ : Statistic Q}
variable {J : Type} [Fintype J] {V : J → Q → ℝ}

theorem slice_reached (ht : 0 < t) (W : Config Q k → ℝ)
    {u : Fin k → Dist Q} (hu : ∀ i, Reached (av μ) (u i)) (j : Fin k) :
    Reached (messages t W μ) (slice W u j) := by
  intro f hf hn hp
  have hc (i : Fin k) : Continuous fun x => f (slice W x i) :=
    hf.comp ((slice_ct i).comp (continuous_const.prodMk continuous_id))
  apply mul_pos ht
  apply lt_of_lt_of_le _ (single_le_sum (f:=fun i => batch (av μ) k (fun x => f (slice W x i)))
    (fun i _ => ((av_mean μ).iid k).pos (hc i) (fun _ _ => hn _)) (mem_univ j))
  exact reached_list (av_mean μ).toRegular (av_support μ) hu _ (hc j) (fun _ => hn _) hp

theorem reach_cloud (l : Valid L b) (hd : drift L = 1) {u : Fin n → Q → ℝ}
    (hu : ∀ i, Reached L (u i)) (hv : 0 ≤ word u) (hp : 0 < p.E (word u)) :
    Reached (av (update p L)) (posterior p ((p:Q → ℝ) * word u)) := by
  intro f hf hn hx
  rw [l.update_test _ hf,observe,hd,mul_one]
  have r : Supports L Set.univ := fun hg h => l.supp hg (fun x _ => h x trivial)
  have he : 0 ≤ weighted p f := fun v => mul_nonneg (total_nn (cone_nn v)) (hn _)
  have hc (n : ℕ) : Continuous (fun z : Fin n → Q → ℝ => weighted p f ((p:Q → ℝ)*word z)) :=
    (weighted_ct p hf).comp (continuous_const.mul (word_ct n))
  have hs (m : ℕ) : 0 ≤ series L (weighted p f) p m := by
    apply div_nonneg _ (by positivity)
    exact r.batch_s l.toRegular m (hc m) (fun _ _ => he _)
  apply mul_pos (exp_pos _)
  refine (l.series_sm (growth_weighted p hf) p).tsum_pos hs n ?_
  apply div_pos _ (by positivity)
  have ho : 0 < weighted p f ((p:Q → ℝ) * word u) := by
    rw [weighted_eq _ _ (mul_nonneg p.nn hv)]
    exact mul_pos hp hx
  exact reached_list l.toRegular r hu _ (hc n) (fun _ => he _) ho

theorem empty_reached (l : Valid L b) (hd : drift L = 1) (p : Dist Q) :
    Reached (av (update p L)) p := by
  let u : Fin 0 → Q → ℝ := Fin.elim0
  have he : word u = 1 := by ext; simp [word]
  have hp : p.E (word u) = 1 := by rw [he]; exact p.const _
  have hx := reach_cloud l hd (u:=u) (fun i => Fin.elim0 i)
    (by rw [he]; exact zero_le_one) (by rw [hp]; norm_num)
  have hy : posterior p ((p : Q → ℝ) * word u) = p := by
    apply Dist.ext
    intro i
    rw [post_apply p (mul_nonneg p.nn (show 0 ≤ word u by rw [he]; exact zero_le_one)) (show 0 < total ((p:Q → ℝ) * word u) from zero_lt_one.trans_eq hp.symm)]
    rw [show total ((p:Q → ℝ) * word u) = 1 from hp, he,mul_one,div_one]
  rwa [hy] at hx

end
end Selection.Optimizers
