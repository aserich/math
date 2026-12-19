module

public import Capacity.LimitMask

/-! The same minimum, with equality characterized by all minimizing cuts,
for fixed points given at increasing finite resolutions. -/
@[expose] public section
namespace Capacity
open Filter Finset
open scoped Topology
noncomputable section

namespace Layout
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Layout ι} {Q : Ch P.Visible}

theorem constant_test {x y : BC} (h : similar x y) :
    Resolution.Same (Resolution.const x) (Resolution.const y) := by
  intro z
  exact congrArg iInf (funext fun _ ↦ Ch.agree_residual h (x:=x) (y:=z) ⟨le_rfl,le_rfl⟩)

def Fixed.progressive (t : P.Fixed Q) : P.Progressive Q where
  x _ := t.x
  y _ := t.y
  incX := monotone_const
  incY := monotone_const
  B i b := constant_test ⟨t.B.1 i b,t.B.2 i b⟩
  D i b := constant_test ⟨t.D.1 i b,t.D.2 i b⟩

theorem Fixed.progressive_cost (t : P.Fixed Q) : t.progressive.cost = P.Ψ Q t :=
  tendsto_nhds_unique t.progressive.value_lim tendsto_const_nhds

theorem complete_optimum (P : Layout ι) (Q : Ch P.Visible) :
    ∃ S₀ : Finset ι, (∀ S, P.slack Q S₀ ≤ P.slack Q S) ∧
      IsLeast (Set.range (fun A : P.Progressive Q ↦ A.cost)) (P.H₀ + P.slack Q S₀) ∧
      ∀ A : P.Progressive Q, A.cost = P.H₀ + P.slack Q S₀ ↔
        ∃ S : Finset ι, P.slack Q S = P.slack Q S₀ ∧ A.Endpoint S := by
  obtain ⟨S₀,hmin,_⟩ := P.optimum Q
  refine ⟨S₀,hmin,⟨⟨(P.point Q S₀).progressive,?_⟩,?_⟩,fun A ↦ ?_⟩
  · exact (P.point Q S₀).progressive_cost.trans (P.point_cost Q S₀)
  · rintro _ ⟨A,rfl⟩
    exact (le_add_of_nonneg_right (sum_nonneg fun i _ ↦
      mul_nonneg (Nat.cast_nonneg _) (A.excess_nn i))).trans (A.lower S₀ hmin)
  constructor
  · intro he
    obtain ⟨S,h⟩ := A.endpoint S₀ hmin he
    exact ⟨S,add_left_cancel (h.value.symm.trans he),h⟩
  rintro ⟨S,hS,h⟩
  rw [h.value,hS]

end Layout
end
end Capacity

