module
public import Selection.Interaction
public import Selection.Principle
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {k : ℕ} {W : (Fin k → Q) → ℝ}
  {a b t : ℝ} {μ ν : Trial Q} {p q r : Dist Q}
  {u : Fin k → Dist Q} {i j : Fin k}

theorem trialOrder (Q : Type) [Fintype Q] : TestOrder (Below (S := Q)) := by
  refine ⟨below_closed continuous_fst continuous_snd,?_⟩
  intro μ ν h e
  exact ⟨fun z => av z normSq,av_ct c_normSq.ct,fun r => r _ c_normSq,h.strict e⟩

/-- A single strictly increasing statistic for finite products. -/
theorem strict_product {I : Type} [Fintype I] {x y : I → Trial Q}
    (h : ∀ i, Below (x i) (y i)) (hn : x ≠ y) :
    ∑ i, av (x i) normSq < ∑ i, av (y i) normSq := by
  obtain ⟨i,hi⟩ := not_forall.mp (mt funext hn)
  exact sum_lt_sum (fun j _ => h j _ c_normSq) ⟨i,mem_univ i,(h i).strict hi⟩

variable {L : Rate Q}

theorem Below.response_le (l : Valid L b) (h : ∀ z, W z ∈ Set.Icc 0 b) (ht : 0 ≤ t)
    (p : Dist Q) (hm : Below μ ν) :
    Below (response p W t L μ) (response p W t L ν) :=
  ((Finer.refl L).add (hm.messages h ht)).update_le
    (l.plus (messages_valid l.ge h ht μ)) (l.plus (messages_valid l.ge h ht ν)) p

theorem av_gain_add (l : Regular L) (W : (Fin k → Q) → ℝ) (t : ℝ) (μ ν : Trial Q) :
    av ν (gain (L + messages t W μ)) = av ν (gain L) + t * cross W μ ν :=
  (av_add ν l.gain_ct (messages_reg t W μ).gain_ct).trans
    (congrArg (av ν (gain L) + ·) (av_messages_gain _ _ _ _))

/-- The factor, site and diagonal identities for a Poisson experiment. -/
theorem poisson_bethe (l : Valid L b) (h : ∀ z, W z ∈ Set.Icc 0 b) (ht : 0 ≤ t) (p : Dist Q) :
    Bethe Below (response p W t L) (value p W t L)
      (fun μ => cost p (L + messages t W μ)) (fun μ => t * energy W μ)
      (fun μ ν => t * cross W μ ν) := by
  constructor
  · intro μ
    rw [value,cross_self]
    ring
  · intro μ ν hm
    rw [cross_self,← mul_sub,← mul_sub]
    exact mul_le_mul_of_nonneg_left (cross_tangent h hm) ht
  intro μ ν hm
  have r := l.plus (messages_valid l.ge h ht μ)
  have s := l.plus (messages_valid l.ge h ht ν)
  have ho := r.cost_tangent s p (hm.imp
    (fun z => (Finer.refl L).add (z.messages h ht))
    (fun z => (Finer.refl L).add (z.messages h ht)))
  rw [av_gain_add l.toRegular,av_gain_add l.toRegular,add_sub_add_left_eq_sub] at ho
  exact ho

theorem comparable_ascent (l : Valid L b) (h : ∀ z, W z ∈ Set.Icc 0 b) (ht : 0 ≤ t)
    (he : ν = response p W t L μ) (hm : Below μ ν ∨ Below ν μ) :
    value p W t L μ ≤ value p W t L ν :=
  (poisson_bethe l h ht p).step he hm

theorem comparable_fixed (l : Valid L b) (h : ∀ z, W z ∈ Set.Icc 0 b) (ht : 0 ≤ t)
    (hm : Below μ (response p W t L μ) ∨ Below (response p W t L μ) μ) :
    ∃ ν, response p W t L ν = ν ∧ value p W t L μ ≤ value p W t L ν := by
  have v : Varies fun _ : Trial Q => L := l.fixed
  exact (poisson_bethe l h ht p).ascend (trialOrder Q)
    (response_ct p continuous_const continuous_const continuous_id @v
      (fun _ => l) (fun _ => h) (fun _ => ht))
    (value_ct p continuous_const continuous_const continuous_id @v
      (fun _ => l) (fun _ => h) (fun _ => ht))
    (fun z => Below.response_le l h ht p z)
    hm

end
end Selection

