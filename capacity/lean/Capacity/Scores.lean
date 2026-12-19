module

public import Capacity.Row

/-! Sum-product arithmetic. Normalization is used only to compare
messages. The implementation can keep integer weights. -/

@[expose] public section
namespace Capacity
open Finset
noncomputable section

abbrev Weight := B₂ → ℝ
abbrev Mark := B₂ × Weight

namespace BP
def normalize (v : Weight) : Weight := fun b ↦ v b / (|v 0|+|v 1|)

theorem scale (v : Weight) {d : ℝ} (hd : 0 < d) :
    normalize (fun b ↦ d*v b) = normalize v := by
  funext b
  simp only [normalize,abs_mul,abs_of_pos hd,← mul_add]
  exact mul_div_mul_left _ _ hd.ne'

theorem positive_multiple (v : Weight) :
    ∃ d : ℝ, 0 < d ∧ ∀ b,normalize v b = d*v b := by
  by_cases h : |v 0|+|v 1| = 0
  · have h0 := abs_eq_zero.mp (show |v 0| = 0 by linarith [abs_nonneg (v 1),abs_nonneg (v 0)])
    have h1 := abs_eq_zero.mp (show |v 1| = 0 by linarith [abs_nonneg (v 0),abs_nonneg (v 1)])
    refine ⟨1,one_pos,fun b ↦ ?_⟩
    rcases (by decide : ∀ b : B₂,b = 0 ∨ b = 1) b with rfl|rfl <;> simp [normalize,h0,h1]
  refine ⟨(|v 0|+|v 1|)⁻¹,inv_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm h)),?_⟩
  exact fun b ↦ div_eq_inv_mul _ _

theorem decide_normalize (v : Weight) : Ch.decideBit (normalize v) = Ch.decideBit v := by
  obtain ⟨d,hd,h⟩ := positive_multiple v
  simp only [Ch.decideBit,h,mul_lt_mul_iff_right₀ hd]

def quiet : Weight := normalize (fun _ ↦ 1)
def fixed (b : B₂) : Weight := normalize fun i ↦ if i = b then 1 else 0
def loss (m : Mark) : ℝ := if Ch.decideBit m.2 ≠ m.1 then 1 else 0

def rawSite {R A I : Type} [CommSemiring R] [Fintype A] [Fintype I]
    (t : A → B₂) (s : I → A → B₂) (l : A → R) (m : I → B₂ → R) (b : B₂) :=
  ∑ a, if t a = b then l a * ∏ i,m i (s i a) else 0

def rawRow {R I : Type} [CommSemiring R] [Fintype I] [DecidableEq I]
    (u : B₂) (m : I → B₂ → R) (b : B₂) :=
  ∑ a : I → B₂, if b+Ch.par a = u then ∏ i,m i (a i) else 0

variable {A I : Type} [Fintype A] [Fintype I]

def site (t : A → B₂) (s : I → A → B₂) (l : A → ℝ) (m : I → Weight) :=
  normalize (rawSite t s l m)

theorem normalized_inputs (m : I → Weight) :
    ∃ d : ℝ, 0 < d ∧ ∀ a : I → B₂, (∏ i,normalize (m i) (a i)) = d*∏ i,m i (a i) := by
  choose r hr he using fun i ↦ positive_multiple (m i)
  exact ⟨∏ i,r i,prod_pos (fun i _ ↦ hr i),fun a ↦ by simp only [he,prod_mul_distrib]⟩

theorem site_norm (t : A → B₂) (s : I → A → B₂) (l : A → ℝ) (m : I → Weight) :
    site t s l (fun i ↦ normalize (m i)) = site t s l m := by
  obtain ⟨d,hd,he⟩ := normalized_inputs m
  unfold site
  refine Eq.trans ?_ (scale _ hd)
  apply congrArg normalize
  funext b
  unfold rawSite
  rw [Finset.mul_sum]
  apply Fintype.sum_congr
  intro a
  rw [he (fun i ↦ s i a)]
  split <;> ring

theorem site_factor (t : A → B₂) (s : I → A → B₂) (l : A → ℝ) (m : I → Weight)
    {d : ℝ} (hd : 0 < d) : site t s (fun a ↦ d*l a) m = site t s l m := by
  unfold site
  refine Eq.trans ?_ (scale _ hd)
  apply congrArg normalize
  funext b
  simp only [rawSite,Finset.mul_sum,mul_ite,mul_zero,mul_assoc]

variable [DecidableEq I]
def row (u : B₂) (m : I → Weight) := normalize (rawRow u m)

theorem row_norm (u : B₂) (m : I → Weight) :
    row u (fun i ↦ normalize (m i)) = row u m := by
  obtain ⟨d,hd,he⟩ := normalized_inputs m
  unfold row
  refine Eq.trans ?_ (scale _ hd)
  apply congrArg normalize
  funext b
  simp only [rawRow,he,Finset.mul_sum,mul_ite,mul_zero]

end BP

namespace Ch
def score (x : BC) (y : x.Y) : Weight := BP.normalize (fun b ↦ x.law b y)
def observe (x : BC) (b : B₂) (f : Weight → ℝ) := (x.law b).E fun y ↦ f (x.score y)
def marked (x : BC) (f : Mark → ℝ) := fair.E fun b ↦ x.observe b fun m ↦ f (b,m)

theorem marked_loss (x : BC) : x.marked BP.loss = x.mistake := by
  simp only [marked,observe,BP.loss,score,BP.decide_normalize,mistake]

theorem marked_null (f : Mark → ℝ) :
    (null B₂).marked f = fair.E fun b ↦ f (b,BP.quiet) := by
  apply FD.agree
  intro b
  refine (FD.pure_E () (fun y ↦ f (b,(null B₂).score y))).trans ?_
  simp [score,null,BP.quiet]

theorem marked_full (f : Mark → ℝ) :
    (full B₂).marked f = fair.E fun b ↦ f (b,BP.fixed b) := by
  apply FD.agree
  intro b
  refine (FD.pure_E b (fun y ↦ f (b,(full B₂).score y))).trans ?_
  simp [score,full,see,BP.fixed]

variable {I : Type} [Fintype I]
theorem observe_mix (p : FD I) (x : I → BC) (b : B₂) (f : Weight → ℝ) :
    (mix p x).observe b f = p.E (fun i ↦ (x i).observe b f) := by
  unfold observe
  change (p.mix (fun i ↦ (x i).law b)).E (fun y ↦ f ((mix p x).score y)) = _
  rw [FD.mix_E]
  apply FD.agree_pos
  intro i hi
  apply FD.agree
  intro y
  exact congrArg f (BP.scale (fun a ↦ (x i).law a y) hi)

theorem marked_mix (p : FD I) (x : I → BC) (f : Mark → ℝ) :
    (mix p x).marked f = p.E (fun i ↦ (x i).marked f) := by
  simp only [marked,observe_mix]
  exact FD.swap _ _ _

end Ch
end
end Capacity

