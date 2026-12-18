module
public import Optimizers.Neighborhood

@[expose] public section
namespace Selection.Optimizers
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L K : Rate Q} {μ ν : Trial Q} {v : Q → ℝ}
variable {N m : ℕ} {h δ s ε T z r opt : ℝ} {Ψ : Statistic Q}
variable {J : Type} [Fintype J] {V : J → Q → ℝ}

theorem open_window (hw : ∀ i, 0 < W i) : ∃ a b, Window W a b ∧ a < 1 := by
  obtain ⟨a,b,H⟩ := has_window hw
  have ha : min a (1/2) < 1 := (min_le_right _ _).trans_lt (by norm_num)
  exact ⟨_,b,⟨lt_min H.pos (by norm_num),ha.le,H.high,fun z =>
    ⟨(min_le_left _ _).trans (H.mem z).1,(H.mem z).2⟩⟩,ha⟩

theorem pure_max (H : Window W a b) (ha : a < 1)
    (h : Dominates a b μ (pureLaw p)) (hm : Bary p μ) : μ = pureLaw p := by
  apply probe_ext hm (fun i => ?_)
  · filter_upwards [near_box (Q:=Q) ha ((show (1:ℝ)<2 by norm_num).trans_le H.high)] with v hv
    exact le_antisymm (h _ hv) (hm.bottom.probe_le (fun i => H.pos.le.trans (hv i).1))
  · simp [av_pure]

variable [Nonempty Q] [DecidableEq Q] {θ : ℝ}

theorem resolve_law (H : Window (table Q k θ) a b) (ha : a < 1) (hk : 2 ≤ k)
    (ht : 0 < t) (hθ : θ ≠ 0) (hs : θ^2 < 1)
    (hm : Attains (Dist.uniform Q) (table Q k θ) t μ)
    (hn : Chosen (Dist.uniform Q) (table Q k θ) t a b
      (profile (Dist.uniform Q) (table Q k θ) t) ν)
    (he : energy (table Q k θ) μ = energy (table Q k θ) ν) : μ = ν := by
  have heq := hn.2 _ hm
  have hb := best_bary H.bound H.one ht.le hm
  by_cases hu : ν = pureLaw (Dist.uniform Q)
  · rw [hu] at heq ⊢
    exact pure_max H ha heq hb
  have hr := full_support (stable H ha hk ht hn) (sq_pos_of_ne_zero hθ) hs hu
  apply message_ext hθ hb (best_bary H.bound H.one ht.le hn.1)
  intro x
  let i : Fin k := ⟨0,by omega⟩
  let j : Fin k := ⟨1,by omega⟩
  have hi : i ≠ j := by simp [i,j]
  rw [← companion j i hi]
  exact equal_on_support H heq he j (fun _ => hr _)

theorem one_law (H : Window (table Q k θ) a b) (ha : a < 1) (hk : 2 ≤ k)
    (ht : 0 < t) (hθ : θ ≠ 0) (hs : θ^2 < 1) :
    DifferentiableAt ℝ (profile (Dist.uniform Q) (table Q k θ)) t ↔
      ∃! μ, Attains (Dist.uniform Q) (table Q k θ) t μ := by
  constructor
  · intro hd
    obtain ⟨ν,hn,_⟩ := distinguished H ha (by omega) ht.le ((optimum H ht.le (Dist.uniform Q)).1)
    have hν : Attains (Dist.uniform Q) (table Q k θ) t ν := hn.1
    refine ⟨ν,hν,fun μ hm => resolve_law H ha hk ht hθ hs hm hn ?_⟩
    exact (time_derivative H ht hd hm).symm.trans (time_derivative H ht hd hν)
  · rintro ⟨μ,hm,h⟩
    exact (equal_slopes H ht hm (fun ν hn => congrArg _ (h ν hn))).differentiableAt

end
end Selection.Optimizers
