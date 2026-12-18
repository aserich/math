module
public import Optimizers.Balanced

@[expose] public section
namespace Selection.Optimizers
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L K : Rate Q} {μ ν : Trial Q} {v : Q → ℝ}
variable {N m : ℕ} {h δ s ε T z r opt : ℝ} {Ψ : Statistic Q}
variable {J : Type} [Fintype J] {V : J → Q → ℝ}

variable [Nonempty Q] {θ : ℝ}

/-- The geometric argument uses only the single-mark channel, neutrality
    and permutations of the labels. -/
structure Stable (μ : Trial Q) (L : Rate Q) (θ b : ℝ) : Prop where
  valid : Valid L b
  drift_one : drift L = 1
  fixed : update (Dist.uniform Q) L = μ
  orbit : ∀ e : Equiv.Perm Q, rotated μ e = μ
  report : ∀ p : Dist Q, Reached (av μ) p →
    Reached L (message θ p) ∧ ∀ i, 0 < message θ p i

theorem Stable.fair (g : Stable μ L θ b) : Reached (av μ) (Dist.uniform Q) := by
  rw [← g.fixed]
  exact empty_reached g.valid g.drift_one _

theorem Stable.orbit_of (g : Stable μ L θ b) (h : Reached (av μ) p)
    (e : Equiv.Perm Q) : Reached (av μ) (p.image e) := by
  intro f hf hn hp
  have hc : Continuous fun x : Dist Q => f (x.image e) := hf.comp (Dist.image_ct e)
  rw [← g.orbit e,rotated_average _ _ hf]
  exact h _ hc (fun x => hn (x.image e)) hp

variable [DecidableEq Q]

theorem stable (H : Window (table Q k θ) a b) (ha : a < 1) (hk : 2 ≤ k)
    (ht : 0 < t) (hm : Chosen (Dist.uniform Q) (table Q k θ) t a b
      (profile (Dist.uniform Q) (table Q k θ) t) μ) :
    Stable μ (messages t (table Q k θ) μ) θ b := by
  have he := best_bary H.bound H.one ht.le hm.1
  have l := messages_valid H.one H.bound ht.le μ
  have hd := neutral he k θ t
  have hf := hm.1.1
  rw [response,zero_add] at hf
  have hp := (optimum H ht.le (Dist.uniform Q)).1
  refine ⟨l,hd,hf,invariant H ha (by omega) ht.le (exchange _ _ _) hp hm,?_⟩
  intro x hx
  have hu : Reached (av μ) (Dist.uniform Q) := hf ▸ empty_reached l hd _
  let i : Fin k := ⟨0,by omega⟩
  let j : Fin k := ⟨1,by omega⟩
  have hi : i ≠ j := by simp [i,j]
  let u := Function.update (fun _ => Dist.uniform Q) i x
  have h (s) : Reached (av μ) (u s) := by
    by_cases hs : s = i
    · simpa only [u,hs,Function.update_self] using hx
    · simpa only [u,Function.update_of_ne hs] using hu
  rw [← companion j i hi]
  exact ⟨slice_reached ht _ h _,fun c => H.pos.trans_le (slice_mem H.mem u j c).1⟩

end
end Selection.Optimizers
