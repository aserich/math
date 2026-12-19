module

public import Capacity.Costs

/-! Equality cases of binary experiments. Equivalence is by mutual
postprocessing, so additional random output labels cause no ambiguity. -/

@[expose] public section
namespace Capacity
open Real Finset
noncomputable section

namespace FD
theorem zero_on {A : Type} [Fintype A] (p : FD A) {f : A → ℝ} (hn : ∀ a,0 ≤ f a)
    (hz : p.E f ≤ 0) {a : A} (ha : 0 < p a) : f a = 0 := by
  have he := single_le_sum (f:=fun a ↦ p a * f a) (fun i _ ↦ mul_nonneg (p.nn i) (hn i))
    (mem_univ a)
  exact le_antisymm (nonpos_of_mul_nonpos_right (he.trans hz) ha) (hn _)

end FD

namespace Ch
variable (x : BC)

theorem mistake_nonneg : 0 ≤ x.mistake :=
  fair.nonneg (fun _ ↦ FD.nonneg _ (fun _ ↦ by split <;> norm_num))

theorem perfect (hx : x.Z ≤ 0) : full B₂ ≤ x := by
  have hm := x.mistake_bound.trans (by linarith : x.Z/2 ≤ 0)
  apply proj (x:=full B₂) (y:=x) (fun y ↦ decideBit (fun i ↦ x.law i y))
  intro b f
  change B₂ → ℝ at f
  change (FD.pure b).E f = _
  rw [FD.pure_E,← (x.law b).const (f b)]
  apply FD.agree_pos
  intro y hy
  let g (i : B₂) (z : x.Y) : ℝ := if decideBit (fun a ↦ x.law a z) ≠ i then 1 else 0
  have hg (i z) : 0 ≤ g i z := by unfold g;split <;> norm_num
  have he : (x.law b).E (g b) = 0 := fair.zero_on
    (f:=fun i ↦ (x.law i).E (g i)) (fun i ↦ FD.nonneg _ (hg i)) hm (FD.unif_pos b)
  have he' := (x.law b).zero_on (hg b) he.le hy
  have h : decideBit (fun i ↦ x.law i y) = b := by
    by_contra hb
    simp [g,hb] at he'
  rw [h]

theorem residual_zero (hx : full B₂ ≤ x) : x.residual fair = 0 :=
  le_antisymm ((residual_anti fair hx).trans_eq (residual_full _)) (residual_nonneg _ _)

theorem residual_one (hx : x ≤ null B₂) : x.residual fair = 1 :=
  le_antisymm ((residual_le _ _).trans_eq FD.ent_fair)
    (((residual_null fair).trans FD.ent_fair).symm.trans_le (residual_anti fair hx))

theorem m_zero_eq : moment x.spectrum 0 = x.observed.E (fun y ↦ (x.bias y:ℝ)^2) := by
  rw [spectrum_moment]; simp

theorem m_Z_bounds : 1 - x.Z ≤ moment x.spectrum 0 ∧ moment x.spectrum 0 ≤ 1 - x.Z^2 := by
  rw [m_zero_eq,Z_post]
  let g (y : x.Y) := 1 - (x.bias y:ℝ)^2
  have hn (y) : 0 ≤ g y := sub_nonneg.mpr (sq_bound _)
  have hs : x.observed.E g = 1 - x.observed.E (fun y ↦ (x.bias y:ℝ)^2) := by
    unfold g
    rw [FD.sub,FD.const]
  have hi : x.observed.E g ≤ x.observed.E (fun y ↦ √(g y)) := by
    exact FD.mono _ fun y ↦ Real.le_sqrt_of_sq_le
      (by rw [sq];exact mul_le_of_le_one_left (hn y) (sub_le_self _ (sq_nonneg _)))
  have hj := x.observed.square_mean (fun y ↦ √(g y))
  simp only [Real.sq_sqrt (hn _)] at hj
  unfold g at hs hi hj
  constructor <;> linarith only [hs,hi,hj]

theorem m_one (hx : full B₂ ≤ x) : moment x.spectrum 0 = 1 := by
  have hu := Z_anti hx
  rw [Z_full] at hu
  exact le_antisymm (moment_range _ _).2 (by linarith only [hu,x.m_Z_bounds.1])

theorem perfect_of_m (hx : moment x.spectrum 0 = 1) : full B₂ ≤ x :=
  x.perfect (by nlinarith only [hx,x.m_Z_bounds.2])

theorem null_of_m (hx : moment x.spectrum 0 = 0) : x ≤ null B₂ := by
  rw [m_zero_eq] at hx
  have he (y : x.Y) : x.law 0 y = x.law 1 y := by
    rcases (x.observed.nn y).eq_or_lt with h|h
    · rw [x.unnorm,x.unnorm 1,← h];ring
    have hh := x.observed.zero_on (f:=fun z ↦ (x.bias z:ℝ)^2) (fun _ ↦ sq_nonneg _) hx.le h
    have hp : x.posterior y 0 = x.posterior y 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hh)
    rw [x.unnorm,x.unnorm 1,hp]
  refine ⟨fun _ ↦ x.law 0,fun b ↦ ?_⟩
  rw [FD.bind_const]
  revert b
  exact bin_case rfl (FD.ext he).symm

theorem m_zero (hx : x ≤ null B₂) : moment x.spectrum 0 = 0 := by
  have hu := Z_anti hx
  rw [Z_null] at hu
  exact le_antisymm (by nlinarith only [hu,x.m_Z_bounds.2]) (moment_range _ _).1

variable {I : Type} [Fintype I]

theorem below_mix (p : FD I) (y : I → BC) (h : ∀ i, x ≤ y i) : x ≤ mix p y := by
  have hs : ∀ i, ∃ k : (y i).Y → FD x.Y, ∀ b,x.law b = ((y i).law b).bind k := h
  choose k hk using hs
  apply refines (x:=x) (y:=mix p y) (fun z ↦ k z.1 z.2)
  intro b f
  refine ((p.const ((x.law b).E f)).symm.trans ?_)
  change _ = (p.mix (fun i ↦ (y i).law b)).E (fun z ↦ (k z.1 z.2).E f)
  rw [FD.mix_E]
  exact FD.agree _ fun i ↦ by rw [hk i,FD.bind_E]

theorem above_mix (p : FD I) (y : I → BC) (h : ∀ i, y i ≤ x) : mix p y ≤ x := by
  have hs : ∀ i, ∃ k : x.Y → FD (y i).Y, ∀ b,(y i).law b = (x.law b).bind k := h
  choose k hk using hs
  apply refines (x:=mix p y) (y:=x) (fun z ↦ p.mix fun i ↦ k i z)
  intro b f
  change (Σ i,(y i).Y) → ℝ at f
  change (p.mix (fun i ↦ (y i).law b)).E f = (x.law b).E (fun z ↦ (p.mix fun i ↦ k i z).E f)
  rw [FD.mix_E]
  simp only [hk,FD.bind_E, FD.mix_E]
  exact p.swap _ (fun i z ↦ (k i z).E fun s ↦ f ⟨i,s⟩)

end Ch

namespace Row
theorem perfect {x : PairList} (h : ∀ q, Ch.full B₂ ≤ x q) (b : Bool) :
    Ch.full B₂ ≤ out x b := by
  apply Ch.perfect
  have hz (q : Bool) : (x q).Z ≤ 0 := (Ch.Z_anti (h q)).trans_eq Ch.Z_full
  simpa only [mul_zero] using upper x hz b

theorem cost_perfect {x : PairList} (h : ∀ q, Ch.full B₂ ≤ x q) : cost x = 0 := by
  apply Ch.residual_zero
  apply Ch.perfect
  exact (Ch.Z_check_high _).trans (sum_nonpos fun j _ ↦
    (Ch.Z_anti (h j.1)).trans_eq Ch.Z_full)

end Row
end
end Capacity

