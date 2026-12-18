module
public import Bethe.Monge

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real
open scoped Classical

namespace Dist
variable {X : Type} [Fintype X]

def half (p q : Dist X) : Dist X :=
  ⟨fun i => (1/2:ℝ) * p i + (1/2:ℝ) * q i, fun i =>
    add_nonneg (mul_nonneg (by norm_num) (p.nn _)) (mul_nonneg (by norm_num) (q.nn _)), by
      rw [sum_add_distrib,← mul_sum,← mul_sum,p.one,q.one]
      norm_num⟩

theorem half_E (p q : Dist X) (f : X → ℝ) :
    (p.half q).E f = (1/2:ℝ) * p.E f + (1/2:ℝ) * q.E f := by
  simp only [E,half,add_mul,mul_assoc,sum_add_distrib,← mul_sum]

theorem half_H {p q : Dist X} (h : p ≠ q) :
    (1/2:ℝ) * p.H + (1/2:ℝ) * q.H < (p.half q).H := by
  obtain ⟨i,hi⟩ : ∃ i, p i ≠ q i := by
    by_contra! h'
    exact h (ext h')
  rw [H,H,H,mul_sum,mul_sum,← sum_add_distrib]
  have hp : (0:ℝ) < 1 / 2 := by norm_num
  have he : (1/2:ℝ) + 1/2 = 1 := by norm_num
  apply sum_lt_sum
  · intro j _
    exact concaveOn_negMulLog.2 (p.nn j) (q.nn j) hp.le hp.le he
  exact ⟨i,mem_univ _,strictConcaveOn_negMulLog.2 (p.nn i) (q.nn i) hi hp hp he⟩

end Dist

variable {c w x y : ℝ} {p q : Dist (Bool × Bool)}

theorem Coupled.half (hp : Coupled x y p) (hq : Coupled x y q) : Coupled x y (p.half q) := by
  constructor
  · intro f
    rw [Dist.half_E,hp.left,hq.left]; ring
  intro f
  rw [Dist.half_E,hp.right,hq.right]; ring

/-- The optimizer in the binary edge formula is unique as a probability law.
The conclusion includes atomic and deterministic marginals. -/
theorem coupling_unique (hc : 0 < c) (hw : 0 ≤ w) (hx : UnitProb x) (hy : UnitProb y) :
    ∃! p, Coupled x y p ∧ edgeTerm c w x y p - log (1+w) = K c w x y := by
  obtain ⟨u,v,h⟩ := Fit.exists_fit hc hw hx hy
  let p := Fit.joint hc hw h
  have hp : Coupled x y p := Fit.coupled hc hw h
  have hv : edgeTerm c w x y p = L c w x y := Fit.maximum hc hw h
  refine ⟨p,⟨hp,by rw [hv,K]⟩,?_⟩
  rintro ρ ⟨hρ,hv'⟩
  by_contra hn
  have hi := edge_le hc hw hx hy (hρ.half hp)
  rw [K,sub_left_inj] at hv'
  unfold edgeTerm at hv hv' hi
  rw [Dist.half_E] at hi
  linarith only [hv,hv',hi,Dist.half_H hn]

end
end Bethe
