-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import PoissonUpper

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]


namespace Counts

variable {α : Type} [Fintype α] {p b N : ℕ}

lemma sampling_pi (P : FiniteLaw α) (G : List α → ℝ) (k : ℕ) :
    sampling P k G =
      (FiniteLaw.pi (fun _ : Fin k => P)).expect (fun z => G (List.ofFn z)) := by
  induction k generalizing G with
  | zero =>
    simp [sampling,FiniteLaw.expect_const]
  | succ k ih =>
    rw [sampling]
    simp_rw [ih]
    let W := fun z : Fin (k+1) → α => (∏ i, P.weight (z i)) * G (List.ofFn z)
    change _ = ∑ z, W z
    rw [← (Fin.consEquiv (fun _ : Fin (k+1) => α)).sum_comp W,Fintype.sum_prod_type]
    simp only [FiniteLaw.expect, FiniteLaw.pi, Finset.mul_sum,W,Fin.prod_univ_succ,
      List.ofFn_succ, Fin.consEquiv, Equiv.coe_fn_mk,Fin.cons_zero, Fin.cons_succ,mul_assoc]

lemma sampling_bonds (G : List (Bond κ N p) → ℝ) (k : ℕ) :
    sampling (bondLaw N p) k G =
    (FiniteLaw.uniform : FiniteLaw (Fin k → κ)).expect
      (fun z => (FiniteLaw.uniform : FiniteLaw (Fin k → Fin (p+1) → Site N)).expect
        fun i => G (List.ofFn (fun l => (z l,i l)))) := by
  rw [sampling_pi]
  unfold bondLaw
  rw [FiniteLaw.expect_pi_bind,FiniteLaw.pi_uniform]
  simp only [FiniteLaw.pi_uniform]

omit [Fintype κ] [Nonempty κ] in
lemma pressure_list_eq (F : Table κ p) {k : ℕ}
    (z : Fin k → κ) (i : Fin k → Fin (p+1) → Site N) :
    pressureList F (List.ofFn (fun j => (z j,i j))) =
    Real.log (∑ σ : Config N, Real.exp (∑ j, F (z j) (fun l => σ (i j l)))) -
      ((max N 1:ℕ):ℝ)*Real.log 2 := by
  let f := fun σ : Config N => Real.exp (∑ j, F (z j) (fun l => σ (i j l)))
  have ht : 0 < ∑ σ, f σ := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hh : Fintype.card (Config N) = 2^max N 1 := by
    simp [Config,Site,Spin]
  simp only [pressureList,FiniteLaw.logMean,FiniteLaw.expMoment,one_mul,div_one,
    List.map_ofFn,List.sum_ofFn,Function.comp_apply,cost,FiniteLaw.expect_uniform,hh]
  rw [Real.log_div ht.ne' (by positivity),Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]

end Counts

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
