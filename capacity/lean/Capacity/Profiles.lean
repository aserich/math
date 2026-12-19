module

public import Capacity.Block

/-! Direct statements on the iterates and the socket law. -/
@[expose] public section
namespace Capacity
open Finset
noncomputable section

namespace Layout
variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Layout ι)
  (Q : Ch P.Visible) (w : ℕ) [NeZero w]

/-- Information of the cut as a difference of conditional output entropies. -/
theorem cut_entropy (S : Finset ι) :
    P.I Q S =
      (P.prior.map (P.other S)).E (fun v ↦
        ((P.prior.fibre (P.other S) v).bind Q.law).ent) -
      P.prior.E (fun u ↦ (Q.law u).ent) := by
  rw [I,Ch.gain_post]
  change (P.prior.map (P.other S)).E (fun v ↦
    ((P.prior.fibre (P.other S) v).bind Q.law).ent -
    (P.prior.fibre (P.other S) v).E fun u ↦ (Q.law u).ent) = _
  rw [FD.sub,FD.fibre_E]

theorem shift_bound (t n : ℕ) :
    (P.line Q w t).cost n - P.H₀ ≤ P.C/w + (∑ z ∈ range n, P.tick Q w t z)/w :=
  (P.line Q w t).prefix_bound (NeZero.pos w) n (P.initial_cost Q w t)
    ((sub_le_self _ (P.J_range _).1).trans (P.J_range _).2)

theorem local_bound {δ : ℝ} (hm : P.Meets Q δ) (t z : ℕ) (hz : 0 < z) :
    δ * (1 - ∏ i, (1-P.h (P.replies Q w t z) i)) - 2*(P.a Q w t z + P.b Q w t z)
      ≤ (P.line Q w t).cost z - P.H₀ := by
  let s := P.localData Q w hm hz t z le_rfl
  exact local_mac univ s.μ s.ν s.n s.k s.h s.u s.v s.d s.e s.hn s.hh s.hu s.hc s.hv
    s.hd s.he s.hdu s.hev s.constraints s.discrepancy s.hA s.hB s.potential

end Layout

namespace Net
variable {ι : Type} [Fintype ι] [DecidableEq ι] (N : Net ι) (Q : Ch N.P.Visible)

theorem tree_law (t : ℕ) (ht : 4*t ≤ N.depth) (l : N.Loc) (i : ι) (q : Bool)
    (f : Mark → ℝ) :
    (FD.unif (N.P.Label i)).E (fun a ↦ (N.space Q).E fun x ↦ f (N.mark Q t l i q a x)) =
    (N.P.ring Q N.F t l.1 i q).marked f := by
  rw [← N.marked_mean Q]
  exact FD.agree _ fun a ↦ (N.exact_tree Q t ht l i q a).eq f

end Net
end
end Capacity


