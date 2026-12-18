module
public import OnePool.PowerSecant
public import Selection.EmpiricalChange
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! Compact moment identification in an injective scalar coordinate. -/
@[expose] public section
open Real Selection MeasureTheory Finset Filter Topology
noncomputable section
namespace Codes.Density

variable {Q : Type} [Fintype Q] {μ ν : Trial Q} {u : Selection.Dist Q → ℝ}

def agrees (μ ν : Trial Q) (u : Selection.Dist Q → ℝ) (f : C(Selection.Dist Q, ℝ)) :=
  ∀ n : ℕ, av μ (fun p => f p * u p ^ n) = av ν (fun p => f p * u p ^ n)

def multipliers (μ ν : Trial Q) {u : Selection.Dist Q → ℝ} (hu : Continuous u) :
    Subalgebra ℝ C(Selection.Dist Q,ℝ) where
  carrier := {g | ∀ f, agrees μ ν u f → agrees μ ν u (g*f)}
  mul_mem' := by
    intro g h hg hh f hf
    rw [mul_assoc]
    exact hg _ (hh _ hf)
  add_mem' := by
    intro g h hg hh f hf n
    simp only [ContinuousMap.mul_apply,ContinuousMap.add_apply,add_mul]
    have cp (b : C(Selection.Dist Q,ℝ)) : Continuous fun p => b p * f p * u p ^ n :=
      (b.continuous.mul f.continuous).mul (hu.pow n)
    rw [av_add μ (cp g) (cp h),av_add ν (cp g) (cp h)]
    exact congrArg₂ (·+·) (hg _ hf n) (hh _ hf n)
  algebraMap_mem' := by
    intro c f hf n
    change av μ (fun p => c * f p * u p ^ n) = av ν (fun p => c * f p * u p ^ n)
    simp only [mul_assoc,av_left,hf n]

theorem powers_identify (hu : Continuous u) (hi : Function.Injective u)
    (h : ∀ n : ℕ, av μ (fun p => u p ^ n) = av ν (fun p => u p ^ n)) :
    μ = ν := by
  have sep : (multipliers μ ν hu).SeparatesPoints := by
    intro p q hp
    let g : C(Selection.Dist Q,ℝ) := ⟨_,hu⟩
    refine ⟨g,⟨g,?_,rfl⟩,fun h => hp (hi h)⟩
    intro f hf n
    change av μ (fun p => u p * f p * u p ^ n) = av ν (fun p => u p * f p * u p ^ n)
    simp only [mul_comm _ (f _),mul_assoc,← pow_succ']
    exact hf (n+1)
  have he : agrees μ ν u 1 := by simpa [agrees] using h
  by_contra hmn
  obtain ⟨f,hf,hd⟩ := separate_av hmn
  let d := |av μ f-av ν f|/3
  obtain ⟨g,hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    (multipliers μ ν hu) sep f hf d (by unfold d; positivity)
  have hc : av μ g.val = av ν g.val := by
    simpa only [mul_one,pow_zero] using (show agrees μ ν u (g.val * 1) from g.property 1 he) 0
  have e (ω : Trial Q) := av_dist ω g.val.continuous hf (ε:=d)
    (fun p => by simpa only [Real.norm_eq_abs] using (hg p).le)
  have h₁ := abs_le.mp (e μ)
  have h₂ := abs_le.mp (e ν)
  have h₃ : |av μ f-av ν f| ≤ d+d := abs_le.mpr ⟨by linarith, by linarith⟩
  unfold d at h₃
  linarith

end Codes.Density
