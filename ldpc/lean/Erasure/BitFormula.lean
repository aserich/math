module
public import Erasure.ErasurePolynomial

@[expose] public section
namespace OnePool.Erasure.Binary
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
  (p : Selection.Dist A) (C : A → Code I) {ε : ℝ}

/-- The expectation over the code is outside the posterior entropy. -/
def curve (x : ℝ) :=
  p.E (fun a => polynomial (C a).uncertainty x) / Fintype.card I

def risk (h : ε ∈ Probability) (D : Code I → Rule I) :=
  p.E (fun a => (joint fun _ => coin h).E fun s => (C a).mistakes s (D (C a))) /
    Fintype.card I

def bit (x : ℝ) := p.E (fun a =>
  polynomial (fun s => (C a).freeCount s / 2) x) / Fintype.card I

theorem at_mask (h : ε ∈ Probability) :
    curve p C ε =
    p.E (fun a => (joint fun _ => coin h).E (C a).uncertainty) / Fintype.card I := by
  simp only [curve,evaluate _ h]

theorem bayes (h : ε ∈ Probability) :
    (∀ D, bit p C ε ≤ risk p C h D) ∧ bit p C ε = risk p C h Code.decode := by
  unfold bit risk
  simp_rw [evaluate _ h]
  refine ⟨fun D => div_le_div_of_nonneg_right (p.mono fun a =>
    Selection.Dist.mono _ fun s => (C a).lower s _) (by positivity),?_⟩
  simp_rw [Code.optimal]

theorem derivative_curve (h : ε ∈ Probability) :
    HasDerivAt (curve p C) (p.E (fun a => (joint fun _ => coin h).E (C a).leverage) /
      Fintype.card I) ε := by
  have hd (a : A) : HasDerivAt (polynomial (C a).uncertainty)
      ((joint fun _ => coin h).E (C a).leverage) ε := by
    have hu : (C a).uncertainty = (C a).bits := funext (C a).uniform_bits
    have hs := derivative (C a).bits h
    simp_rw [Code.increment] at hs
    rw [hu]
    exact hs
  exact (HasDerivAt.fun_sum (u:=univ) (fun a _ => (hd a).const_mul (p a))).div_const _

theorem bit_derivative (h : ε ∈ Probability) : bit p C ε = ε * deriv (curve p C) ε / 2 := by
  rw [(derivative_curve p C h).deriv,bit]
  simp only [evaluate _ h,Selection.Dist.div,Code.mean_free _ h,Selection.Dist.left]
  ring

theorem support {a b : ℝ} (ha : a ∈ Probability) (hb : b ∈ Probability) :
    curve p C a + (b-a)*deriv (curve p C) a ≤ curve p C b := by
  have hs (r) := full_support (C r).bits
    (fun j => by rw [Code.increment]; exact (C r).pivotal_mono j) ha hb
  have h := p.mono hs
  rw [Selection.Dist.add,Selection.Dist.left] at h
  have he (r) : (C r).uncertainty = (C r).bits := funext (C r).uniform_bits
  rw [(derivative_curve p C ha).deriv,curve,curve,← mul_div_assoc,← add_div]
  simp_rw [he]
  simp_rw [(derivative _ ha).deriv,Code.increment] at h
  exact div_le_div_of_nonneg_right h (by positivity)

theorem convex : ConvexOn ℝ Probability (curve p C) := by
  refine ⟨convex_Icc 0 1,?_⟩
  intro x hx y hy a b ha hb he
  have hu : a • x + b • y ∈ Probability := convex_Icc (0:ℝ) 1 hx hy ha hb he
  have h1 := mul_le_mul_of_nonneg_left (support p C hu hx) ha
  have h2 := mul_le_mul_of_nonneg_left (support p C hu hy) hb
  let z := a • x + b • y
  have h3 : a * (x-z) + b * (y-z) = 0 := by
    rw [mul_sub,mul_sub,sub_add_sub_comm,← add_mul,he,one_mul]
    exact sub_self _
  rw [smul_eq_mul (α:=ℝ) a (curve p C x),smul_eq_mul (α:=ℝ) b (curve p C y)]
  exact le_trans (le_of_eq (by
    change curve p C z = a*(curve p C z + (x-z)*deriv (curve p C) z)
      + b*(curve p C z + (y-z)*deriv (curve p C) z)
    rw [mul_add,mul_add b,add_add_add_comm,← add_mul,he,one_mul,
        ← mul_assoc,← mul_assoc,← add_mul,h3,zero_mul,add_zero])) (add_le_add h1 h2)

end
end OnePool.Erasure.Binary
