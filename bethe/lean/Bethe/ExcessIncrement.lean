module
public import Bethe.BondIncrement

@[expose] public section
namespace Bethe.Excess
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Channel
variable {c w t r x y u v : ℝ}

theorem L_upper (hc : 1 ≤ c) (hw : 0 ≤ w) (ht : 0 ≤ t)
    (hx : UnitProb x) (hy : UnitProb y) :
    L c (w+t) x y ≤ L c w x y + t := by
  apply csSup_le (values_ne _ _ hx hy)
  rintro _ ⟨p,hp,rfl⟩
  have he := p.mono (weight_step hc hw ht)
  rw [Dist.add,Dist.const] at he
  have h₁ := edge_le (zero_lt_one.trans_le hc) hw hx hy hp
  unfold edgeTerm at *
  linarith only [he,h₁]

theorem L_lower (hc : 1 ≤ c) (hw : 0 ≤ w) (ht : 0 ≤ t)
    (h : Fit c w x y u v) (hu : Allowed c u) (hv : Allowed c v) :
    L c w x y + t*(1/(1+c+w)) - t^2 ≤ L c (w+t) x y := by
  have hp := zero_lt_one.trans_le hc
  let p := Fit.joint hp hw h
  have he := p.mono (weight_reverse hc hw ht)
  rw [Dist.sub,Dist.left,Dist.const,Dist.sub] at he
  have hs : t*(1/(1+c+w)) ≤ t*p.E (rate c w) :=
    mul_le_mul_of_nonneg_left (rate_lower hp hw h hu hv) ht
  have hl := edge_le hp (add_nonneg hw ht) (Fit.marginal hp hw h) (Fit.marginal hp hw h.flip)
    (Fit.coupled hp hw h)
  rw [← Fit.maximum hp hw h]
  change edgeTerm c (w+t) x y p ≤ L c (w+t) x y at hl
  change edgeTerm c w x y p + _ - _ ≤ _
  unfold edgeTerm at *
  linarith only [he,hs,hl]

open Bethe.Tree

def bond (c w x y : ℝ) := K c w x y - baseBond c w

theorem bond_eq (hc : 0 < c) (hw : 0 ≤ w) (x y : ℝ) :
    bond c w x y = L c w x y - log (1+w/(1+c)) := by
  rw [bond,K,baseBond,log_div (by positivity) (by positivity)]
  ring

theorem upper (hc : 1 ≤ c) (hw : 0 ≤ w) (ht : 0 ≤ t)
    (hx : UnitProb x) (hy : UnitProb y) :
    bond c (w+t) x y ≤ bond c w x y + t := by
  have hp := zero_lt_one.trans_le hc
  rw [bond_eq hp (add_nonneg hw ht),bond_eq hp hw]
  have he : log (1+w/(1+c)) ≤ log (1+(w+t)/(1+c)) := log_le_log (by positivity)
    (add_le_add le_rfl (div_le_div_of_nonneg_right (le_add_of_nonneg_right ht) (by positivity)))
  linarith only [he,L_upper hc hw ht hx hy]

theorem lower (hc : 1 ≤ c) (hw : 0 ≤ w) (ht : 0 ≤ t)
    (h : Fit c w x y u v) (hu : Allowed c u) (hv : Allowed c v) :
    bond c w x y - t^2 ≤ bond c (w+t) x y := by
  have hp := zero_lt_one.trans_le hc
  rw [bond_eq hp (add_nonneg hw ht),bond_eq hp hw]
  linarith only [log_step (show 1 ≤ 1+c by linarith) hw ht,L_lower hc hw ht h hu hv]

theorem calibrated (hc : 1 ≤ c) (hw : 0 ≤ w) (ht : 0 ≤ t)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : x = spin c (u+g c w v)) (hy : y = spin c (v+g c w u)) :
    bond c w x y - t^2 ≤ bond c (w+t) x y := by
  subst x y
  have hp := zero_lt_one.trans_le hc
  exact lower hc hw ht (GW.pair_fit hp hw u v) (spin_allowed hp hu) (spin_allowed hp hv)

end
end Bethe.Excess
