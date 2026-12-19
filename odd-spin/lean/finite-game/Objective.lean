import Unshuffle

namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


namespace CSP

open Counts Bulk Fusion

variable {κ : Type} {p n : ℕ}

/-- A list of constraints in the ordinary random-literal model. -/
abbrev Instance (κ : Type) (n p : ℕ) := List (Counts.Bond (Labels κ p) n p)

def objective (F : Table κ p) (xs : Instance κ n p) (σ : Config n) :=
  (xs.map (cost (signed F) σ)).sum

def opt (F : Table κ p) (xs : Instance κ n p) :=
  Finset.univ.sup' Finset.univ_nonempty (objective F xs)

def scaled (β : ℝ) (F : Table κ p) : Table κ p :=
  fun e x => β*F e x

def Admissible (F : Table κ p) := ∀ e s, |F e s| ≤ 1

theorem opt_regular (n : ℕ) {F : Table κ p} (h : Admissible F) :
    Regular (opt (n:=n) F) 1 := by
  refine ⟨zero_le_one,?_,?_,?_⟩
  · intro xs ys hp
    unfold opt
    rw [show objective F xs = objective F ys from
      funext (fun σ => (hp.map (cost (signed F) σ)).sum_eq)]
  · intro a xs
    have hu (σ : Config n) : |cost (signed F) σ a| ≤ 1 := h _ _
    refine abs_sub_le_iff.mpr ⟨sub_le_iff_le_add.mpr ?_,sub_le_iff_le_add.mpr ?_⟩
    · apply Finset.sup'_le
      intro σ hc
      rw [show objective F (a::xs) σ = cost (signed F) σ a + objective F xs σ from rfl]
      exact add_le_add (le_abs_self _ |>.trans (hu σ)) (Finset.le_sup' _ hc)
    · apply Finset.sup'_le
      intro σ hc
      have h₁ : objective F (a::xs) σ ≤ opt F (a::xs) := Finset.le_sup' _ hc
      rw [show objective F (a::xs) σ = cost (signed F) σ a + objective F xs σ from rfl] at h₁
      linarith [(abs_le.mp (hu σ)).1]
  · obtain ⟨σ,_,hs⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (objective (n:=n) F [])
    rw [opt,hs]; simp [objective]

lemma squeeze (F : Table κ p) {β : ℝ} (hβ : 0 < β) (xs : Instance κ n p) (hn : 0 < n) :
    β*opt F xs - n*Real.log 2 ≤ pressureList (signed (scaled β F)) xs ∧
      pressureList (signed (scaled β F)) xs ≤ β*opt F xs := by
  have he (σ : Config n) :
      (xs.map (cost (signed (scaled β F)) σ)).sum = β*objective F xs σ := by
    rw [show cost (N:=n) (signed (scaled β F)) σ =
      (fun a => β*cost (signed F) σ a) from rfl, List.sum_map_mul_left]; rfl
  unfold pressureList
  simp_rw [he]
  constructor
  · have hh : Fintype.card (Config n) = 2^n := by
      simp [Config,Site,Spin,max_eq_left (show 1 ≤ n from hn)]
    let f := fun σ : Config n => Real.exp (β*objective F xs σ)
    have ht : 0 < ∑ σ, f σ := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
    simp only [FiniteLaw.logMean,FiniteLaw.expMoment,one_mul,div_one,FiniteLaw.expect_uniform,hh]
    rw [Real.log_div ht.ne' (by positivity),Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    obtain ⟨σ,h,hs⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (objective F xs)
    refine sub_le_sub ?_ le_rfl
    rw [opt,hs]
    exact (Real.le_log_iff_exp_le ht).mpr
      (Finset.single_le_sum (f:=f) (fun _ _ => (Real.exp_pos _).le) h)
  · refine (FiniteLaw.logMean_mono _ (by norm_num)
      (g:=fun _ => β*opt F xs) ?_).trans (FiniteLaw.logMean_const _ one_ne_zero _).le
    exact fun σ => mul_le_mul_of_nonneg_left (Finset.le_sup' _ (Finset.mem_univ _)) hβ.le

end CSP


end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
