module
public import Sockets.Information
public import Sockets.Dependence

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S T Q Y : Type} [Fintype S] [Fintype Q] {k d m n : ℕ} {a b c h t : ℝ}
  {L K U V : Rate S} {D E : Fin k → Rate S} {v : S → ℝ}
  {p : Dist S} {μ ν : Fin k → Trial Q} {q : Fin k → Dist Q}
  {W : Rate (Config Q k)}

/-- Unused ports receive a constant likelihood. Their entire conditional
    cost is the marginal cost of the factor. -/
theorem Localized.unused {w : Fin k → Fin m} {R : Fin m → Rate (Config Q k)}
    (l : Localized w R) {r : Fin m} {i : Fin k} (h : r ≠ w i)
    (u : Dist Q) (μ : Fin k → Trial Q) :
    known u (message (R r) μ i) = H (R r) μ := by
  refine Eq.trans (u.eq (g := fun _ => H (R r) μ) ?_) (u.const _)
  intro x
  apply congrArg (inputs μ)
  funext v
  exact l r _ _ fun f hf => congrArg phi (hf.ignore h v x)

theorem Localized.charge {w : Fin k → Fin m} {R : Fin m → Rate (Config Q k)}
    (l : Localized w R) (h : ∀ i, Block (R i) b) (hq : ∀ i, Bary (q i) (μ i)) :
    ∑ r, penalty (R r) μ = (∑ r, known (joint q) (R r)) +
      ((∑ i, H (R (w i)) μ) - ∑ r, H (R r) μ) -
      ∑ i, known (q i) (message (R (w i)) μ i) := by
  have he (r : Fin m) : penalty (R r) μ =
      known (joint q) (R r) - H (R r) μ +
        ∑ i, (H (R r) μ - known (q i) (message (R r) μ i)) := by
    rw [penalty_eq (h r) hq,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  have hi (i : Fin k) : ∑ r, (H (R r) μ - known (q i) (message (R r) μ i)) =
      H (R (w i)) μ - known (q i) (message (R (w i)) μ i) := by
    rw [sum_eq_single (w i) _ (by simp)]
    exact fun r _ hr => sub_eq_zero.mpr (l.unused hr (q i) μ).symm
  simp only [he]
  rw [sum_add_distrib,sum_sub_distrib,sum_comm (s := univ) (t := univ)]
  simp only [hi,sum_sub_distrib]
  ring

theorem consumed {R : Fin k → Rate Q} {A : Fin d → Rate Q} (v : Fin k → Fin d)
    (p : Fin d → Dist Q) (h : ∀ i, Chan (A i) a) (hb : 1 ≤ b) (r : ∀ i, Chan (R i) b) :
    (∑ i, known (p i) (sites v A R i)) =
      (∑ i, known (p i) (A i)) + ∑ j, known (p (v j)) (R j) := by
  have he (i) : known (p i) (sites v A R i) =
      known (p i) (A i) + ∑ j, known (p i) (keepFor v R i j) := by
    rw [sites,known_both (h i) (stack_chan hb (keep_chan v hb r i)),
      known_stack hb (keep_chan v hb r i)]
  simp only [he]
  rw [sum_add_distrib,sum_comm]
  refine congrArg (_ + ·) (sum_congr rfl fun j _ => ?_)
  rw [sum_eq_single (v j) _ (by simp)]
  · simp [keepFor]
  intro i _ hi
  simp [keepFor,hi,known_skip]

end
end Sockets

