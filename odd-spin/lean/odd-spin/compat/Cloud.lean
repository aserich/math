-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Arm

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]


namespace Cavity

open Fusion Counts
attribute [local instance] carrierMeasurable carrierBorel

variable {p L : ℕ} {α : Type} [Fintype α]

lemma expect_menu (P : FiniteLaw α) (f : α → control L p) (G : List (control L p) → ℝ)
    (k : ℕ) :
    sampling (menu P f).law k (fun xs => G (xs.map (menu P f).v)) =
      sampling P k (fun ys => G (ys.map f)) := by
  induction k generalizing G with
  | zero => rfl
  | succ k ih =>
    rw [sampling,sampling]
    simp only [List.map_cons]
    refine Eq.trans ?_ (menu_mean P f (fun a => sampling P k (fun ys => G (a::ys.map f))))
    exact FiniteLaw.expect_congr _ fun a => ih (fun v => G ((menu P f).v a::v))

def turns (k : ℕ) : FiniteLaw (Fin k → κ) := FiniteLaw.uniform

lemma sign_array (k : ℕ) (u : Fin k → control L p) (g : List (Message κ L p) → ℝ) :
    signedAvg (List.ofFn u) g =
      (turns k).expect (fun z => g (List.ofFn (fun l => (u l,z l)))) := by
  induction k generalizing g with
  | zero => simp [signedAvg]
  | succ k ih =>
    rw [List.ofFn_succ,signedAvg,ih]
    simp_rw [← coin_mean]
    rw [FiniteLaw.expect_comm]
    unfold turns
    conv_rhs =>
      rw [FiniteLaw.expect_uniform,← (Fin.consEquiv (fun _ : Fin (k+1) => κ)).sum_comp,
        Fintype.sum_prod_type,← Fintype.card_congr (Fin.consEquiv (fun _ : Fin (k+1) => κ)),
        Fintype.card_prod,Nat.cast_mul]
    simp only [List.ofFn_succ (n := k),Fin.consEquiv,Equiv.coe_fn_mk,Fin.cons_zero,Fin.cons_succ,
      FiniteLaw.expect_uniform]
    rw [div_mul_eq_div_div_swap]
    simp only [Finset.sum_div]

def output (F : Table κ p) (j : Fin (p+1)) (P : FiniteLaw α) (f : α → Source L)
    (S : Point L) {k : ℕ} (e : Fin k → κ) :=
  (FiniteLaw.pi (fun _ : Fin k => tuples P p)).expect (fun z =>
    value (expand F j S (List.ofFn (fun i => (f ∘ z i,e i)))))

def averaged (F : Table κ p) (j : Fin (p+1)) (P : FiniteLaw α) (f : α → Source L)
    (S : Point L) (k : ℕ) :=
  (turns k).expect (output F j P f S)

lemma cloud_cost (F : Table κ p) (j : Fin (p+1)) (P : FiniteLaw α) (f : α → Source L)
    {S : Point L} (h : Firm S) (k : ℕ) :
    averaged F j P f S k =
    sampling (reference P j f).law k (fun xs =>
      signedAvg (xs.map (reference P j f).v) (fun ms => value (stack F S ms))) := by
  unfold reference
  rw [expect_menu _ _ (fun ys => signedAvg ys (fun ms => value (stack F S ms))),sampling_pi]
  unfold averaged output
  rw [FiniteLaw.expect_comm]
  apply FiniteLaw.expect_congr
  intro a
  rw [List.map_ofFn,sign_array]
  apply FiniteLaw.expect_congr
  intro e
  rw [expand_cost h,List.map_ofFn]
  rfl

end Cavity

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
