module
public import Selection.EditCode

/-! Conditional log losses for a discrete observation with a finite target. -/
@[expose] public section
open Real Selection Finset Filter
noncomputable section
namespace Sparse.Edits
variable {Ω X S : Type} [Fintype S] {p : Ω → ℝ} {σ : Ω → S} {x : Ω → X}

/-- Pointwise Bayes rule including zero-mass observation fibres. -/
structure Observation (p : Ω → ℝ) (σ : Ω → S) (x : Ω → X) where
  marginal : X → ℝ
  pos : ∀ a, 0 ≤ marginal a
  total : HasSum marginal 1
  post : X → Selection.Dist S
  joint : ∀ y : X × S, HasSum
    (fun ω : {ω // (x ω, σ ω) = y} => p ω.val) (marginal y.1 * post y.1 y.2)

variable (Q : Observation p σ x)
theorem Observation.positive (hn : ∀ i, 0 ≤ p i) {ω} (h : 0 < p ω) :
    0 < Q.post (x ω) (σ ω) := by
  have hh := Q.joint (x ω,σ ω)
  have he := (hh.summable.le_tsum ⟨ω,rfl⟩ (fun w _ => hn w.val)).trans_eq hh.tsum_eq
  exact pos_of_mul_pos_right (h.trans_le he) (Q.pos _)

theorem Observation.loss_bound (hn : ∀ i, 0 ≤ p i) (f : X → S → ℝ)
    (hf : ∀ a s, 0 ≤ f a s) {C : ℝ} (hc : ∀ a, (Q.post a).E (f a) ≤ C) :
    ∃ r, r ≤ C ∧ HasSum (fun ω => p ω * f (x ω) (σ ω)) r := by
  let R := fun a => Q.marginal a * (Q.post a).E (f a)
  have hR (a) : R a ≤ Q.marginal a * C :=
    mul_le_mul_of_nonneg_left (hc a) (Q.pos a)
  have hS : Summable R := (Q.total.mul_right C).summable.of_nonneg_of_le
    (fun a => mul_nonneg (Q.pos a) ((Q.post a).nonneg (hf a))) hR
  let g := fun y : X × S => Q.marginal y.1 * Q.post y.1 y.2 * f y.1 y.2
  have hg (a) : HasSum (fun s => g (a,s)) (R a) := by
    convert! hasSum_fintype (fun s => g (a,s)) using 1
    simp only [R,g,Selection.Dist.E,mul_sum,mul_assoc]
  have hg' : Summable g := (summable_prod_of_nonneg (fun y =>
    mul_nonneg (mul_nonneg (Q.pos _) ((Q.post _).nn _)) (hf _ _))).mpr
      ⟨fun a => (hg a).summable,hS.congr fun a => (hg a).tsum_eq.symm⟩
  have eg : ∑' y, g y = ∑' a, R a := by
    rw [hg'.tsum_prod]
    exact tsum_congr fun a => (hg a).tsum_eq
  refine ⟨∑' a, R a, (hasSum_le hR hS.hasSum (Q.total.mul_right C)).trans_eq (one_mul _),?_⟩
  let e := Equiv.sigmaFiberEquiv (fun ω => (x ω, σ ω))
  rw [← e.hasSum_iff]
  let F := (fun ω => p ω * f (x ω) (σ ω)) ∘ e
  have hF (y : X × S) : HasSum (fun w => F ⟨y,w⟩) (g y) := by
    refine ((Q.joint y).mul_right (f y.1 y.2)).congr_fun fun w => ?_
    symm
    change p w.val * f y.1 y.2 = p w.val * f (x w.val) (σ w.val)
    exact congrArg (fun z : X × S => p w.val * f z.1 z.2) w.property.symm
  have hs : Summable F := (summable_sigma_of_nonneg (fun w =>
    mul_nonneg (hn _) (hf _ _))).mpr
      ⟨fun y => (hF y).summable,hg'.congr fun y => (hF y).tsum_eq.symm⟩
  exact hs.hasSum_iff.mpr (hs.tsum_sigma.trans
    ((tsum_congr fun y => (hF y).tsum_eq).trans eg))

def Observation.surprise (ω : Ω) := -log (Q.post (x ω) (σ ω))
def Observation.conditional := ∑' ω, p ω * Q.surprise ω

theorem Observation.integrable (hn : ∀ i, 0 ≤ p i) :
    HasSum (fun ω => p ω * Q.surprise ω) Q.conditional := by
  suffices hh : ∀ a, (Q.post a).E (fun s => -log (Q.post a s)) ≤ Fintype.card S by
    obtain ⟨_,_,h⟩ := Q.loss_bound hn (fun a s => -log (Q.post a s))
      (fun a s => neg_nonneg.mpr (log_nonpos ((Q.post a).nn s) ((Q.post a).le s))) hh
    exact h.summable.hasSum
  intro a
  rw [Selection.Dist.E]
  refine (sum_le_sum (g:=fun _ => (1:ℝ)) ?_).trans_eq (by simp)
  intro s _
  have e := gibbs_point ((Q.post a).nn s) one_pos
  rw [log_one] at e
  linarith [(Q.post a).nn s]
end Sparse.Edits
