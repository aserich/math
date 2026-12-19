-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Extract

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

variable {p N : ℕ}

def bin (r : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0,g => g 0
  | n+1,g => r * bin r n (fun k => g (k+1)) + (1-r)*bin r n g

lemma bin_expect {α : Type} [Fintype α] (r : ℝ) (n : ℕ) (P : FiniteLaw α)
    (G : α → ℕ → ℝ) :
    P.expect (fun a => bin r n (G a)) = bin r n (fun k => P.expect (fun a => G a k)) := by
  induction n generalizing G with
  | zero => rfl
  | succ n ih =>
    simp only [bin,FiniteLaw.expect_add,FiniteLaw.expect_mul_left]
    rw [ih (fun a k => G a (k+1)),ih G]

lemma active_sampling (R : Rate p) (n : ℕ) (G : List (Bond κ N p) → ℝ) :
    sampling (drawLaw R N) n (fun ds => G (live ds)) =
      bin R.r n (fun k => sampling (bondLaw N p) k G) := by
  induction n generalizing G with
  | zero => rfl
  | succ n ih =>
    let g := fun a k => sampling (bondLaw N p) k (fun xs => G (a::xs))
    let c := bin R.r n (fun k => sampling (bondLaw N p) k G)
    have he (d : Draw κ N p) : sampling (drawLaw R N) n (fun ds => G (live (d::ds))) =
        if d.real then bin R.r n (g (d.sign,d.edge)) else c := by
      by_cases h : d.real
      · simp only [live,h,ite_true]
        exact ih (fun xs => G ((d.sign,d.edge)::xs))
      · simp only [live,h,Bool.false_eq_true,ite_false]
        exact ih G
    have hr := real_mean R (fun e a => bin R.r n (g (e,a))) c
    have hh := bin_expect R.r n (bondLaw N p) g
    simp only [bondLaw,FiniteLaw.expect_bind] at hh
    unfold coinMean at hr
    rw [sampling,funext he,bin]
    have hs : (fun k => sampling (bondLaw N p) (k+1) G) =
        fun k => FiniteLaw.uniform.expect fun e => FiniteLaw.uniform.expect (fun a => g (e,a) k) := by
      funext k
      rw [sampling,show bondLaw N p = _ from rfl]
      simp only [bondLaw,FiniteLaw.expect_bind,g]
    rw [hs,← hh]
    change _ = _ + _ * c
    linarith

theorem graph_bin (R : Rate p) (F : Table κ p) (N b : ℕ) :
    graph R F N b =
      bin R.r (N*b) (fun k => sampling (bondLaw N p) k (pressureList F)) := by
  rw [graph_sampling,active_sampling]

lemma bin_const (r : ℝ) (n : ℕ) (c : ℝ) : bin r n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [bin,ih]; ring

lemma bin_sub (r : ℝ) (n : ℕ) (f g : ℕ → ℝ) :
    bin r n (fun k => f k - g k) = bin r n f - bin r n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => rw [bin,bin,bin,ih,ih]; ring

lemma bin_var (r : ℝ) (n : ℕ) (z : ℝ) :
    bin r n (fun k => ((k:ℝ)-z)^2) = n*r*(1-r)+((n:ℝ)*r-z)^2 := by
  induction n generalizing z with
  | zero => simp [bin]
  | succ n ih =>
    rw [bin]
    simp_rw [Nat.cast_succ,show ∀ x : ℝ, x+1-z = x-(z-1) by intro x; ring]
    rw [ih,ih]; ring

end Counts

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
