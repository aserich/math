module
public import Bethe.StubPairs

@[expose] public section
namespace Bethe.CM.Config
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.GW
variable {C : Config} {W c : ℝ} {D : Data W}


namespace Wire

/-- Apply the same permutation to all stubs of a wiring. -/
def act (e : Equiv.Perm C.Stub) : Equiv.Perm C.Wire where
  toFun σ := ⟨σ.put.trans e⟩
  invFun σ := ⟨σ.put.trans e.symm⟩
  left_inv σ := by
    refine congrArg Wire.mk (Equiv.ext fun s => ?_)
    simp
  right_inv σ := by
    refine congrArg Wire.mk (Equiv.ext fun s => ?_)
    simp

theorem conjugate (e : Equiv.Perm C.Stub) (σ : C.Wire) (s : C.Stub) :
    (act e σ).mate s = e (σ.mate (e.symm s)) := rfl

theorem transport (M N : C.Matching) (σ : C.Wire) (h : σ.matching = M) :
    (act (M.realize.put.symm.trans N.realize.put) σ).matching = N := by
  refine Subtype.ext (funext fun s => ?_)
  let e := M.realize.put.symm.trans N.realize.put
  have he (t : C.Stub) : σ.mate t = M.realize.mate t :=
    (congrFun (congrArg Subtype.val h) t).trans (M.mate t).symm
  change (act e σ).mate s = _
  rw [conjugate,he,← N.mate]
  simp [e,mate]

theorem same_mass (M N : C.Matching) :
    (∑ σ : C.Wire, if σ.matching = M then (1:ℝ) else 0) =
    (∑ σ : C.Wire, if σ.matching = N then (1:ℝ) else 0) := by
  let e := M.realize.put.symm.trans N.realize.put
  refine Fintype.sum_equiv (act e) _ _ fun σ => ?_
  have h : σ.matching = M ↔ (act e σ).matching = N := by
    refine ⟨transport M N σ,fun h => ?_⟩
    have hh : ((act e).symm (act e σ)).matching = M := transport N M _ h
    simpa only [Equiv.symm_apply_apply] using hh
  simp only [h]

theorem chance (M : C.Matching) :
    (equiprobable C.Wire).real {σ | σ.matching = M} = (Fintype.card C.Matching:ℝ)⁻¹ := by
  let f (N : C.Matching) := ∑ σ : C.Wire, if σ.matching = N then (1:ℝ) else 0
  have h : ∑ N, f N = Fintype.card C.Wire := by
    unfold f
    rw [sum_comm]
    simp
  have he : (Fintype.card C.Matching:ℝ) * f M = Fintype.card C.Wire := by
    rw [← h]
    simp_rw [show ∀ N, f N = f M from fun N => same_mass N M]
    simp
  have hm : MeasurableSet {σ : C.Wire | σ.matching = M} := (Set.toFinite _).measurableSet
  rw [← setIntegral_one_eq_measureReal,← integral_indicator hm,equiprobable_integral]
  change f M / Fintype.card C.Wire = _
  rw [← one_div,div_eq_div_iff (by positivity) (by positivity),one_mul,mul_comm]
  exact he

/-- The bijection sampler pushes forward to the uniform probability
measure on *all* perfect matchings of the original stubs. -/
theorem uniform_matching (C : Config) :
    MeasurePreserving matching (equiprobable C.Wire) (equiprobable C.Matching) := by
  have hm : Measurable (matching (C:=C)) := measurable_of_countable _
  refine ⟨hm,ext_iff_measureReal_singleton.mpr (fun M => ?_)⟩
  rw [measureReal_def,Measure.map_apply hm (measurableSet_singleton M),single_prob]
  exact chance M

end Wire

end
end Bethe.CM.Config
