module
public import Selection.Entropy

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q T I : Type} [Fintype S] [Fintype Q] [Fintype T] [Fintype I] [DecidableEq I]
  {p q : Dist S} {k : ℕ} {u : Fin k → Dist Q} {μ : Trial Q} {W : (Fin k → Q) → ℝ}
  {v : S → ℝ} {a s t b : ℝ} {L : Rate S}

/-- Conditional dependence created at a factor, in nats. -/
def totalCorrelation (q : Dist (I → Q)) :=
  (∑ i, entropy (q.image fun z => z i)) - entropy q

theorem totalCorrelation_nonneg (q : Dist (I → Q)) : 0 ≤ totalCorrelation q := by
  let u := fun i => q.image fun z => z i
  have hp (z) (hz : q z ≠ 0) : ∀ i ∈ univ, u i (z i) ≠ 0 :=
    fun i _ => image_support q (fun x => x i) z hz
  have h := entropy_le (q := joint u) (fun z hz => prod_ne_zero_iff.mpr (hp z hz))
  have hg : q.E (fun z => log (joint u z)) = q.E (fun z => ∑ i, log (u i (z i))) :=
    E_on_support _ (fun z hz => log_prod (hp z hz))
  rw [hg,q.sum univ (fun z i => log (u i (z i)))] at h
  refine sub_nonneg.mpr (h.trans_eq ?_)
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun i _ => congrArg Neg.neg
    (q.image_E (fun z => z i) (fun x => log (u i x))).symm

theorem log_prior (u : I → Dist Q) (W : (I → Q) → ℝ) :
    (joint u).E (fun z => W z * log (joint u z)) =
      ∑ i, (joint u).E (fun z => W z * log (u i (z i))) := by
  rw [← Dist.sum _ univ (fun z i => W z * log (u i (z i)))]
  exact E_on_support _ (fun z hz => by rw [← mul_sum,joint_apply,log_prod (prod_ne_zero_iff.mp hz)])

theorem joint_slot (u : Fin k → Dist Q) (W : (Fin k → Q) → ℝ) (i : Fin k) (f : Q → ℝ) :
    (joint u).E (fun z => W z * f (z i)) = (u i).E (fun x => slice W u i x * f x) := by
  classical
  rw [← multi_eq,← multi_at _ u i]
  refine (u i).eq fun x => ?_
  unfold slice
  rw [multi_eq,multi_eq,← Dist.right]
  apply E_on_support
  intro z hz
  have he : x = z i := by
    by_contra hn
    rw [joint_update] at hz
    have he : atom x (z i) = 0 := ite_eq_right hn
    exact hz (by rw [he,zero_mul])
  rw [he]

theorem joint_marginal (u : Fin k → Dist Q) (i : Fin k) :
    (joint u).image (fun z => z i) = u i := by
  refine Dist.ext_E fun f => ?_
  rw [Dist.image_E]
  simpa [slice,multi_eq] using joint_slot u (fun _ => 1) i f

theorem entropy_joint (u : Fin k → Dist Q) : entropy (joint u) = ∑ i, entropy (u i) := by
  have h := log_prior u (fun _ => 1)
  simp only [one_mul] at h
  unfold entropy
  rw [h,← sum_neg_distrib]
  refine sum_congr rfl fun i _ => congrArg Neg.neg ?_
  exact ((Dist.image_E (joint u) (fun z => z i) (fun x => log (u i x))).symm.trans
    (congrArg (fun p : Dist Q => p.E fun x => log (u i x)) (joint_marginal u i)))

/-- The expected posterior total correlation at one mark. In a discrete
    channel sum this expression over outputs. In a Poisson model it is a rate. -/
def dependence (W : (Fin k → Q) → ℝ) (u : Fin k → Dist Q) :=
  multi W u * totalCorrelation (tilted (joint u) W)

theorem dependence_nn (h : 0 ≤ W) (u : Fin k → Dist Q) : 0 ≤ dependence W u :=
  mul_nonneg ((joint u).nonneg h) (totalCorrelation_nonneg _)

/-- The factor penalty equals the information about all inputs minus the
    sum of the individual informations. The right side contains only
    continuous integrands, even at impossible observations. -/
theorem dependence_eq (h : 0 ≤ W) (u : Fin k → Dist Q) :
    dependence W u = (joint u).E (fun z => phi (W z)) +
      ((k:ℝ)-1) * phi (multi W u) - ∑ i, (u i).E (fun x => phi (slice W u i x)) := by
  let q := tilted (joint u) W
  let m := multi W u
  have h1 : (joint u).E (fun z => phi (W z)) - phi m =
      -m * entropy q - (joint u).E (fun z => W z * log (joint u z)) :=
    balance_of_tilt (joint u) h
  have h2 (i : Fin k) : (u i).E (fun x => phi (slice W u i x)) - phi m =
      -m * entropy (q.image fun z => z i) -
      (joint u).E (fun z => W z * log (u i (z i))) := by
    rw [joint_slot u W i (fun x => log (u i x))]
    apply entropy_balance
    intro f
    rw [Dist.image_E,← joint_slot]
    exact tilted_E (joint u) h (fun z => f (z i))
  have hh := sum_congr (s₁ := univ) rfl (fun i _ => h2 i)
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← log_prior,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hh
  change m * ((∑ i, entropy (q.image fun z => z i)) - entropy q) =
    _ + ((k:ℝ)-1) * phi m - _
  linarith

end
end Selection

