module
public import Dilute.Trial
public import Dilute.Two

@[expose] public section
namespace Selection.Dilute
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {r a t : ℝ} (hr : r ∈ Set.Icc (0:ℝ) (1/2))

theorem trial_J (a t : ℝ) :
    Statement.J prior (W a) t (trial hr) =
      cost prior (messages t (W a) (trial hr)) - t * price a r := by
  unfold Statement.J Statement.inbox Statement.poisson
  simp only [Statement.draws_eq]
  change bethe prior (W a) t (trial hr) = _
  unfold bethe
  rw [edge]
  norm_num [cost]

def penalty (a r : ℝ) :=
  phi (1+a) + 2*r*a^2/(1-r) + (a*r)^2/(1-r)^2

include hr in
theorem penalty_le (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    price a r ≤ r^2 * penalty a r := by
  have hr0 := hr.1
  have hr1 : 0 < 1-r := by linarith [hr.2]
  have ha0 := ha.1
  have h₁ : phi (1-a*ratio r) ≤ (a*ratio r)^2 := by
    have hu := mul_le_mul_of_nonneg_left (ratio_bds hr).2 ha0.le
    simpa [sub_eq_add_neg] using phi_sq (x:=-(a*ratio r)) (by linarith [ha.2])
  have h₂ : phi (1+a*ratio r^2) ≤ (a*ratio r^2)^2 :=
    phi_sq (by positivity)
  have he : r^2 * penalty a r = r^2 * phi (1+a) +
      2*r*(1-r)*(a*ratio r)^2 + (1-r)^2*(a*ratio r^2)^2 := by
    unfold penalty ratio
    field_simp
  rw [he,price]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ (by positivity)))
    (mul_le_mul_of_nonneg_left h₂ (by positivity))

def margin (a d r : ℝ) :=
  d*(1-d*r)*phi (1+a^2*(1-2*(d*r))) - penalty a r

theorem certificate (ha : a ∈ Set.Ioo (0:ℝ) 1) (ht : 0 ≤ t) (hs : 2*t*r ≤ 1/2) :
    t*r^2*margin a (2*t) r ≤ Statement.J prior (W a) t (trial hr) := by
  have h : |a| ≤ 1 := by rw [abs_of_pos ha.1];exact ha.2.le
  have he := (point_floor h (s:=2*t*r)
    ⟨mul_nonneg (by positivity) hr.1,hs⟩).trans (site_lower hr h ht)
  rw [trial_J]
  refine le_trans ?_ (sub_le_sub he (mul_le_mul_of_nonneg_left (penalty_le hr ha) ht))
  unfold margin
  exact le_of_eq (by ring)

end
end Selection.Dilute
