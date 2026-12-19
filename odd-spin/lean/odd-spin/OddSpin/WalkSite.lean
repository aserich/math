module
public import OddSpin.ScalarSteps

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Backward induction over the finite list of field levels -/
open Set Heat Real
variable {ms : List ℝ} {a c : ℝ} {n : ℕ}

theorem Rises.induction (s : Rises ms) (hc : 0 ≤ c) :
    ∃ C : ℝ, ∀ {n : ℕ} {a : ℝ}, Tiny a → (n:ℝ)*a^2=c → ∀ x b : ℝ,
      |price ms (s.chain a n x b) - ((s.run c).F x-b-c*s.total/2)| ≤ C*a := by
  induction s with
  | nil =>
    refine ⟨0,fun _ _ x b => ?_⟩
    rw [chain,run,exponential_cost,total,mul_zero,zero_div,sub_zero]
    simp [terminal]
  | @push m q ms s ih =>
    obtain ⟨C,hC⟩ := ih
    obtain ⟨D,hD⟩ := (s.run c).bw
    let U := c*q.val*(2*exp 1)
    let V := c*q.val*(2*(D+4))*noiseCost*exp (c*q.val/2)
    have hn := (abs_nonneg _).trans (hD 0)
    have hq := q.property.1
    have hc₀ := noiseCost_nn
    have hp : 0 ≤ V := by unfold V; positivity
    refine ⟨C+U+V,?_⟩
    intro n a ha he x b
    let h := stepSize a q
    let d := b+n*offset h
    let l := s.run c
    let P := signsLaw h n
    have herr : |free P m (fun z => price ms (s.chain a n (x+z) d)) -
        free P m (fun z => l.F (x+z) + (-d-c*s.total/2))| ≤ C*a := by
      refine free_error P m.property.1 fun z => ?_
      rw [show l.F (x+z) + (-d-c*s.total/2) = l.F (x+z)-d-c*s.total/2 by ring]
      exact hC ha he _ _
    rw [free_plus P,show P=signsLaw h n from rfl,dice_eq] at herr
    have h₀ := stepSize_small ha q
    have hwalk : |dice m h n l.F x - (l.step m (c*q.val)).F x| ≤ V*a :=
      (dice_error hD m x ⟨h₀.1,h₀.2.trans ha.open.2.le⟩ (stepSize_id he q)).trans
        (mul_le_mul_of_nonneg_left h₀.2 hp)
    have hoff : |n*offset h - c*q.val/2| ≤ U*a := offset_total ha he q
    rw [chain,price,free_map,run,total]
    change |free (signsLaw h n) m (fun z => price ms (s.chain a n (x+z) d)) -
      ((l.step m (c*q.val)).F x-b-c*(q.val+s.total)/2)| ≤ _
    rw [abs_le] at herr hwalk hoff ⊢
    unfold d at *
    constructor <;> linarith

theorem Rises.revenue (s : Rises (0::ms)) (ho : ordered ms) (hc : 0≤c)
    (y : Mark ms) (hb : s.total ≤ 1)
    (he : ∀ t ∈ Ico (0:ℝ) 1, Moment.pair (vec y) t = s.up t) :
    ∃ C : ℝ, ∀ {n : ℕ} {a : ℝ}, Tiny a → (n:ℝ)*a^2=c →
      |Layer.revenue (ms:=ms) (copies (0::ms) (s.chain a 1 0 0) n) -
        (site c (Heat.law 1 c (Moment.pair (vec y))) - c/2)| ≤ C*a := by
  obtain ⟨C,hC⟩ := s.induction hc
  refine ⟨C,fun {n a} ha hh => ?_⟩
  rw [chain_copies,s.site_eq ho hc y hb he]
  have h := hC ha hh 0 0
  rw [sub_zero,price,free,ite_eq_left rfl] at h
  exact h


end
end OddSpin.Layer
