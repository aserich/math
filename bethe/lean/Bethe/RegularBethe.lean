module
public import Bethe.RegularMaximum
public import Bethe.GWNormalizer

@[expose] public section
namespace Bethe.Regular
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c d w v h y u r s t a b : ℝ}


open GW

def score (d c w x : ℝ) :=
  site c 0 x + d/2*K c w x x

theorem pair_formula (hc : 0 < c) (hw : 0 ≤ w) (u : ℝ) :
    pairLog c w u u = log (A c w (exp u)) - 2*log (exp u+c) := by
  have he : 1 + w*(ℓ c u*ℓ c u + c*k c u*k c u) =
      A c w (exp u)/(exp u+c)^2 := by
    unfold ℓ k A;field_simp
  rw [pairLog,he,log_div (A_pos hc hw (exp_pos _)).ne' (by positivity),log_pow]
  norm_num

theorem minus_formula (hc : 0 < c) (hw : 0 ≤ w) (u : ℝ) :
    log (Channel.minus c w (spin c u)) = log (exp u+c+w) - log (exp u+c) := by
  rw [← log_div (by positivity) (by positivity)]
  congr 1; unfold Channel.minus spin; field_simp; ring

theorem factor (he : defect d c w v = 0) :
    A c w (rho d v) = (rho d v+c+w)*Q d c v := by
  rw [defect_ratio] at he
  rw [A,Q,← rho_mul]
  linear_combination rho d v*he

theorem phi_fixed (hc : 0 < c) (hw : 0 ≤ w) (he : defect d c w v = 0) :
    score d c w (spin c (d*v)) + d/2*log (1+w) = phi d c w v := by
  have hg := (defect_iff hc hw d v).mp he
  have hx : spin c (d*v) = spin c ((d-1)*v+g c w ((d-1)*v)) := by
    rw [hg];congr 1;ring
  have hr := rho_pos d v
  have hl := log_mul (show rho d v + c + w ≠ 0 by positivity) (Q_pos hc d v).ne'
  rw [← factor he] at hl
  have hs : log (Q d c v) = site c 0 (spin c (d*v)) + d*v*spin c (d*v) := by
    rw [Q,site_spin hc,site];ring
  rw [score,edge_identity hc hw hx hx,pair_formula hc hw,contribution,
    minus_formula hc hw,hg,phi]
  change site c 0 (spin c (d*v)) + d/2 *
    (log (rho d v+c+w) - log (rho d v+c) + spin c (d*v)*v +
     (log (rho d v+c+w) - log (rho d v+c) + spin c (d*v)*v) -
     (log (A c w (rho d v)) - 2*log (rho d v+c)) - log (1+w)) + _ = _
  rw [hl,hs]
  ring

theorem score_zero (hc : 0 < c) (hw : 0 ≤ w) (d : ℝ) :
    score d c w (floorProb c) = log (1+c) + d/2*(log (1+w/(1+c))-log (1+w)) := by
  have he := phi_fixed hc hw (defect_zero d c w)
  rw [mul_zero,spin_zero,disordered d hc hw] at he
  linarith

end
end Bethe.Regular
