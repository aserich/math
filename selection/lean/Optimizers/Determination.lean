module
public import Optimizers.Dominance
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

@[expose] public section
namespace Selection.Optimizers
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L K : Rate Q} {μ ν : Trial Q} {v : Q → ℝ}
variable {N m : ℕ} {h δ s ε T z r opt : ℝ} {Ψ : Statistic Q}
variable {J : Type} [Fintype J] {V : J → Q → ℝ}

def monoTest (l : List Q) (p : Dist Q) : ℝ := (l.map (fun i => p i)).prod

theorem mono_ct (l : List Q) : Continuous (monoTest l) := by
  induction l with
  | nil => exact continuous_const
  | cons i l ih => exact (Dist.continuous_apply i).mul ih

def WeightedEqual (μ ν : Trial Q) (f : C(Dist Q,ℝ)) : Prop :=
  ∀ l : List Q, av μ (fun p => f p * monoTest l p) = av ν (fun p => f p * monoTest l p)

/-- Multipliers preserving all weighted moments form an algebra. -/
def multipliers (μ ν : Trial Q) : Subalgebra ℝ C(Dist Q,ℝ) where
  carrier := {g | ∀ f, WeightedEqual μ ν f → WeightedEqual μ ν (g*f)}
  mul_mem' := by
    intro g h hg hh f hf
    rw [mul_assoc]
    exact hg _ (hh _ hf)
  add_mem' := by
    intro g h hg hh f hf l
    simp only [ContinuousMap.mul_apply,ContinuousMap.add_apply,add_mul]
    have cp (b : C(Dist Q,ℝ)) : Continuous fun p => b p * f p * monoTest l p :=
      (b.continuous.mul f.continuous).mul (mono_ct l)
    rw [av_add μ (cp g) (cp h),av_add ν (cp g) (cp h)]
    exact congrArg₂ (·+·) (hg _ hf l) (hh _ hf l)
  algebraMap_mem' := by
    intro c f hf l
    change av μ (fun p => c * f p * monoTest l p) = av ν (fun p => c * f p * monoTest l p)
    simp only [mul_assoc,av_left,hf l]

theorem separates (μ ν : Trial Q) : (multipliers μ ν).SeparatesPoints := by
  intro p q hp
  obtain ⟨i,hi⟩ : ∃ i, p i ≠ q i := by
    by_contra! h
    exact hp (Dist.ext h)
  let g : C(Dist Q,ℝ) := ⟨_,Dist.continuous_apply i⟩
  refine ⟨g,⟨g,?_,rfl⟩,hi⟩
  intro f hf l
  change av μ (fun p => p i * f p * monoTest l p) = av ν (fun p => p i * f p * monoTest l p)
  simp only [mul_comm _ (f _),mul_assoc]
  exact hf (i :: l)

theorem moments_determine (h : ∀ l : List Q, av μ (monoTest l) = av ν (monoTest l)) : μ = ν := by
  have he : WeightedEqual μ ν 1 := by
    intro l
    simpa only [ContinuousMap.one_apply,one_mul] using h l
  by_contra hmn
  obtain ⟨f,hf,hd⟩ := separate_av hmn
  let d := |av μ f-av ν f|/3
  obtain ⟨g,hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    (multipliers μ ν) (separates μ ν) f hf d (by unfold d; positivity)
  have hc : av μ g.val = av ν g.val := by
    simpa only [mul_one,monoTest,List.map_nil,List.prod_nil]
      using (show WeightedEqual μ ν (g.val * 1) from g.property 1 he) []
  have e (ω : Trial Q) := av_dist ω g.val.continuous hf (ε:=d)
    (fun p => by simpa only [Real.norm_eq_abs] using (hg p).le)
  have h₁ := abs_le.mp (e μ)
  have h₂ := abs_le.mp (e ν)
  have h₃ : |av μ f-av ν f| ≤ d+d := abs_le.mpr ⟨by linarith, by linarith⟩
  unfold d at h₃
  linarith

end
end Selection.Optimizers
