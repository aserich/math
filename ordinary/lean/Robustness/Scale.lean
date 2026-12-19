module
public import RowLP.Statement

@[expose] public section
namespace RowLP.Stability
open MultiView.Many MultiView.Gaussian MultiView.Information
open Finset hiding diag
open Matrix Real Filter Topology ProbabilityTheory MeasureTheory
noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]

variable {I Ω : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace Ω]
  {S : Tables V I} {A : Edge V → ℝ} {a L θ t : ℝ} {M : ℕ}

/-- An auxiliary table, used only inside the proof. -/
def shrink (θ : ℝ) (S : Tables V I) (A : Edge V → ℝ) : Tables V I :=
  fun p => θ * (S p - center A p) + θ^2 * center A p

def proxy (θ : ℝ) (A : Edge V → ℝ) : Edge V → ℝ := fun e => θ^2 * A e

theorem shrink_test (θ : ℝ) (S : Tables V I) (A : Edge V → ℝ) (u : Item V I → ℝ) :
    testValue (shrink θ S A) (proxy θ A) u = testValue S A (fun p => θ*u p) := by
  refine sum_congr rfl fun p _ => ?_
  unfold affine piece shrink center proxy
  split <;> ring

theorem shrink_moments (hθ : θ ∈ Set.Icc (0:ℝ) 1) {μ : Measure Ω}
    {X : Ω → Tables V I} (h : Moments μ X A t M) :
    Moments μ (fun x => shrink θ (X x) A) (proxy θ A) t M := by
  intro U hu u hb hs
  have hh := h U hu (fun p => θ*u p) (fun p => by
    rw [abs_mul,abs_of_nonneg hθ.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hθ.2).trans (hb p))
    (fun p hp => by rw [hs p hp,mul_zero])
  simpa only [shrink_test] using hh

theorem proxy_boundary (A : Edge V → ℝ) (θ : ℝ) (B : Finset V) :
    boundary (proxy θ A) B = θ^2 * boundary A B := by
  simp [boundary,proxy,mul_sum,mul_ite]

omit [Fintype I] in
theorem crossing_min (ha : 0 ≤ a)
    (h : ∀ B : Finset V, B.Nonempty → B ≠ univ → a ≤ boundary A B)
    (r : V) (e : Tuple V I) : a * mistake r e ≤ crossing e A := by
  by_cases he : e = MultiView.Many.diag (e r)
  · have hc : crossing e A = 0 := by
      conv_lhs => rw [he]
      simp [crossing,MultiView.Many.diag]
    rw [hc,mistake,ite_eq_left he,mul_zero]
  have hv := sum_le_sum (s := objects e) (fun i hi =>
    h (group e i) (proper he hi).1 (proper he hi).2)
  rw [sum_const,nsmul_eq_mul,cross_twice] at hv
  have hp : (2:ℝ) ≤ (objects e).card := by exact_mod_cast several r e he
  rw [mistake,ite_eq_right he,mul_one]
  linarith only [hv,mul_le_mul_of_nonneg_right hp ha]

omit [Fintype I] in
theorem shrink_tuple (θ : ℝ) (S : Tables V I) (A : Edge V → ℝ)
    (i : I) (e : Tuple V I) :
    weight (shrink θ S A) e - weight (shrink θ S A) (MultiView.Many.diag i) =
      θ * (weight S e - weight S (MultiView.Many.diag i)) + θ*(1-θ)*crossing e A := by
  rw [weight,weight,weight,weight,crossing,← sum_sub_distrib,← sum_sub_distrib,
    mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases he : e p.val.1 = e p.val.2 <;>
    simp [shrink,entry,center,MultiView.Many.diag,he] <;> ring

def distance (z y : Tuple V I → ℝ) : ℝ := ∑ e, |z e - y e|

theorem distance_order (r : V) {z : Tuple V I → ℝ} (hz : Rows z) :
    distance z (truth r) = 2 * wrong r z := by
  have one (e : Tuple V I) : |z e - truth r e| =
      truth r e - z e + 2 * (z e * mistake r e) := by
    unfold truth mistake
    split
    · next he =>
      have hn := hz.missing_nn r (e r)
      unfold missing at hn
      rw [← he] at hn
      rw [abs_of_nonpos (by linarith)]
      ring
    simp [abs_of_nonneg (hz.nonneg e),two_mul]
  have budget : (∑ e, z e) = ∑ e, truth (I:=I) r e := by
    simpa using (hz.eval r (fun _ => 1)).trans
      (((diagonal_rows (I:=I) r).eval r (fun _ => 1)).symm)
  simp_rw [distance,one]
  rw [sum_add_distrib,sum_sub_distrib,budget,sub_self,zero_add,← mul_sum,wrong]

/-- Every approximate competitor is tested. -/
def Protected (r : V) (w : Tuple V I → ℝ) (g : ℝ) : Prop :=
  ∀ z, Rows z → z ≠ truth r →
    g * distance z (truth r) < value w (truth r) - value w z

theorem protected_of_shrink (r : V) (h0 : 0 < θ) (h1 : θ ≤ 1) (ha : 0 ≤ a)
    (h : ∀ B : Finset V, B.Nonempty → B ≠ univ → a ≤ boundary A B)
    (win : Robust r (shrink θ S A) 1) :
    Protected r (weight S) ((1-θ)*a/2) := by
  intro z hz hne
  have hw := win (weight (shrink θ S A)) (fun e => by simp) z hz hne
  have hl : θ * (value (weight S) z - value (weight S) (truth r)) +
      θ*(1-θ)*a*wrong r z ≤ value (weight (shrink θ S A)) z -
        value (weight (shrink θ S A)) (truth r) := by
    rw [hz.value_gap r,hz.value_gap r,wrong,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro e _
    rw [shrink_tuple]
    linarith only [mul_le_mul_of_nonneg_left (crossing_min ha h r e)
      (mul_nonneg (mul_nonneg h0.le (sub_nonneg.mpr h1)) (hz.nonneg e))]
  rw [distance_order r hz]
  apply lt_of_mul_lt_mul_left _ h0.le
  linarith only [hl,hw]

theorem weaken {r : V} {w : Tuple V I → ℝ} {a b : ℝ}
    (h : Protected r w a) (le : b ≤ a) : Protected r w b := by
  intro z hz hn
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right le
    (sum_nonneg fun _ _ => abs_nonneg _)) (h z hz hn)

end
end RowLP.Stability
