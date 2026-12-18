module
public import Optimizers.Span

@[expose] public section
namespace Selection.Optimizers
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L K : Rate Q} {μ ν : Trial Q} {v : Q → ℝ}
variable {N m : ℕ} {h δ s ε T z r opt : ℝ} {Ψ : Statistic Q}
variable {J : Type} [Fintype J] {V : J → Q → ℝ}

variable [Nonempty Q] {θ : ℝ}

theorem nonzero_direction (h : p ≠ Dist.uniform Q) : ∃ j, direction p j ≠ 0 := by
  by_contra! h0
  apply h
  apply Subtype.ext
  funext j
  change p j = (Fintype.card Q:ℝ)⁻¹
  have he := sub_eq_zero.mp (h0 j)
  exact (eq_inv_of_mul_eq_one_right he)

theorem Stable.all_rays (g : Stable μ L θ b) (h : Reached (av μ) p)
    (hta : 0 < θ^2) (htb : θ^2 < 1) : Rays (logs L).topologicalClosure (direction p) := by
  intro e c hc
  convert g.ray (g.orbit_of h e.symm) hta htb hc using 1
  funext i
  simp [direction,image_value]

theorem Stable.interior (g : Stable μ L θ b) (h : Reached (av μ) p)
    (hn : p ≠ Dist.uniform Q) (hta : 0 < θ^2) (htb : θ^2 < 1)
    (q : Dist Q) (hq : ∀ i, 0 < q i) : Reached (av μ) q := by
  rw [← soft_log q hq]
  apply g.closed_lists
  exact span_all (fun c => (logs L).le_topologicalClosure (constant_log _ c))
    (g.all_rays h hta htb) (centered p) (nonzero_direction hn) _

end
end Selection.Optimizers
