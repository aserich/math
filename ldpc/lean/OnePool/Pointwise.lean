module
public import OnePool.Stationary

@[expose] public section
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
noncomputable section
namespace Codes.Density

theorem ridge_test (p : Bias) : ConeTest (fun v => ridge v p) := by
  refine ⟨ridge_v _,convex_Ici _,?_⟩
  intro u hu v hv a b ha hb he
  have hh := Real.convexOn_mul_log.2
    (show p.E u ∈ Set.Ici 0 from p.nonneg hu)
    (show p.E v ∈ Set.Ici 0 from p.nonneg hv) ha hb he
  have hw : p.E (a • u + b • v) = a*p.E u + b*p.E v := by
    change p.E (fun i => a*u i + b*v i) = _
    rw [p.add,p.left,p.left]
  simp only [ridge,phi,hw,smul_eq_mul] at hh ⊢
  linarith

theorem thin_finer {K : Rate Bool} (h : Chan K 2) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Finer (blend skipObs K t) K := by
  intro f hf
  change (1-t) * skipObs f + t * K f ≤ K f
  nlinarith [mul_le_mul_of_nonneg_left (h.base f hf) (sub_nonneg.mpr ht.2)]

namespace Scheme
variable {A R : Type} [Fintype A] [Fintype R]
variable (P : Scheme A R) (L : A → Rate Bool)

def trialEnergy (t : ℝ) (u : Belief) :=
  P.α.E fun a => gain (L a ⋆ₛ copies (blend skipObs (P.feed u) t) (P.v a)) fair

def insertion (t : ℝ) (u : Belief) :=
  P.trialEnergy L t u + P.mean * P.ρ.E (fun r =>
    ((1-(P.j r + 1:ℝ)*t)/(P.j r + 1:ℝ)) * checkCost (P.j r+1) u)

theorem thinner (hL : ∀ a, Chan (L a) 2) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (u : Belief) : P.trialEnergy L t u ≤ P.energy L u := by
  have ht' : Chan (blend skipObs (P.feed u) t) 2 :=
    (skip_chan (by norm_num : (1:ℝ) ≤ 2)).mix (P.feed_chan u)
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  have he := thin_finer (P.feed_chan u) ht
  apply P.α.mono
  intro a
  have hk : Finer (copies (blend skipObs (P.feed u) t) (P.v a)) (copies (P.feed u) (P.v a)) :=
    stack_order (by norm_num) (by norm_num) (fun _ => ht') (fun _ => P.feed_chan _) (fun _ => he)
  exact compare_left (stack_chan (by norm_num) fun _ => ht') (P.repeats _ _)
    (hL a) hk _ (ridge_test fair)

/-- The insertion gain, per bit, at any trial law. All terms are in nats. -/
theorem pointwise (hL : ∀ a, Chan (L a) 2) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (u : Belief) : P.insertion L t u ≤ P.J L u + P.mean * ((1-t) * log 2) := by
  have hc : P.ρ.E (fun r =>
      ((1-(P.j r + 1:ℝ)*t)/(P.j r + 1:ℝ)) * checkCost (P.j r+1) u)
      + P.ρ.E (fun r => P.j r / (P.j r + 1:ℝ) * checkCost (P.j r+1) u) ≤
      (1-t)*log 2 := by
    rw [← P.ρ.add]
    refine le_trans (P.ρ.mono (g:=fun _ => (1-t)*log 2) fun r => ?_) (P.ρ.const _).le
    rw [← add_mul,show (1-(P.j r + 1:ℝ)*t)/(P.j r+1:ℝ) + P.j r/(P.j r+1:ℝ) = 1-t
      by field_simp; ring]
    exact mul_le_mul_of_nonneg_left (checkCost_range _ _).2 (sub_nonneg.mpr ht.2)
  have hd := mul_le_mul_of_nonneg_left hc P.mean_pos.le
  unfold insertion J tax
  linarith [P.thinner L hL ht u]
end Scheme
end Codes.Density
