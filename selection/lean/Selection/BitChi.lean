module
public import Selection.BitDivergence

/-! A variational chain rule with chi-square control.  Smoothing a likelihood
test under the null removes one coordinate. Conditional independence allows
the *full* posterior to be used in the one-edge bound. -/
@[expose] public section
open Selection Real Finset
noncomputable section
namespace Sparse.SBM
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]

theorem positive_mean (p : Selection.Dist X) {f : X → ℝ} (hf : ∀ x, 0 < f x) :
    0 < p.E f := by
  obtain ⟨i, hi⟩ : ∃ i, 0 < p i := by
    by_contra! h
    have hu := sum_nonpos (s := univ) (fun i _ => h i)
    rw [p.one] at hu
    exact one_pos.not_ge hu
  exact sum_pos' (fun x _ => mul_nonneg (p.nn x) (hf x).le)
    ⟨i,mem_univ _,mul_pos hi (hf i)⟩

theorem interior_mean (p : Selection.Dist X) {f : X → ℝ}
    (hf : ∀ x, f x ∈ Set.Ioo (0:ℝ) 1) :
    p.E f ∈ Set.Ioo (0:ℝ) 1 := by
  have h := positive_mean p (f := fun x => 1 - f x) (fun x => sub_pos.mpr (hf x).2)
  rw [p.sub,p.const] at h
  exact ⟨positive_mean p (fun x => (hf x).1), sub_pos.mp h⟩

theorem log_cell {p q z : ℝ} (hp : 0 < p) (hq : 0 < q) (hz : 0 < z) :
    q * log z ≤ p*z-q+q*(q/p-1) := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
    (div_pos (mul_pos hp hz) hq)) hq.le
  rw [log_div (mul_pos hp hz).ne' hq.ne',log_mul hp.ne' hz.ne',mul_sub q (_ / q),
    mul_div_cancel₀ _ hq.ne'] at h
  have h' := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hq hp)) hq.le
  rw [log_div hq.ne' hp.ne'] at h'
  linarith

theorem chi_cell {p q a b : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hq : q ∈ Set.Ioo (0:ℝ) 1) (ha : 0 < a) (hb : 0 < b) :
    (1-q)*log a + q*log b ≤ log ((1-p)*a+p*b) + (q-p)^2/(p*(1-p)) := by
  have hp0 := sub_pos.mpr hp.2
  have hp1 := hp.1
  let c := (1-p)*a+p*b
  have hc : 0 < c := add_pos (mul_pos hp0 ha) (mul_pos hp1 hb)
  have h := add_le_add (log_cell hp0 (sub_pos.mpr hq.2) (div_pos ha hc))
    (log_cell hp1 hq.1 (div_pos hb hc))
  rw [log_div ha.ne' hc.ne',log_div hb.ne' hc.ne'] at h
  have e : (1-p)*(a/c) + p*(b/c) = 1 := by
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_self hc.ne']
  have hz : (1-q)*((1-q)/(1-p)-1) + q*(q/p-1) = (q-p)^2/(p*(1-p)) := by
    field_simp
    ring
  change _ ≤ log c + _
  linarith

omit [Fintype I] in
theorem smooth_pos {f : (I → Bool) → ℝ} (hf : ∀ y, 0 < f y) (i : I) {t : ℝ}
    (ht : t ∈ Set.Ioo (0:ℝ) 1) (y) : 0 < smooth i t f y :=
  add_pos (mul_pos (sub_pos.mpr ht.2) (hf _)) (mul_pos ht.1 (hf _))

variable (priorLaw : Selection.Dist X) {W : X → I → ℝ} {t : ℝ}

theorem conditional_log (hW : ∀ x i, W x i ∈ Set.Ioo (0:ℝ) 1)
    (f : (I → Bool) → ℝ) (i : I) :
    let K := fun x => bits (W x)
    let P := mix priorLaw K
    P.E f = P.E (fun y => smooth i ((post priorLaw K y).E (fun x => W x i)) f y) := by
  intro K P
  have he (y) : smooth i ((post priorLaw K y).E (fun x => W x i)) f y =
      (post priorLaw K y).E (fun x => smooth i (W x i) f y) := by
    simp only [smooth,Dist.add,Dist.right,Dist.sub,Dist.const]
  rw [funext he]
  unfold P
  rw [bayes priorLaw K (fun x => smooth i (W x i) f),mix_E]
  exact priorLaw.eq fun x => average_bit _ i (Set.Ioo_subset_Icc_self (hW x i)) _

theorem one_edge_chi (hW : ∀ x i, W x i ∈ Set.Ioo (0:ℝ) 1)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) {f : (I → Bool) → ℝ} (hf : ∀ y, 0 < f y) (i : I) :
    let K := fun x => bits (W x)
    let P := mix priorLaw K
    P.E (fun y => log (f y)) ≤ P.E (fun y => log (smooth i t f y)) +
      P.E (fun y => ((post priorLaw K y).E (fun x => W x i) - t)^2/(t*(1-t))) := by
  intro K P
  rw [conditional_log priorLaw hW (fun y => log (f y)) i,← P.add]
  exact P.mono fun y => chi_cell ht (interior_mean _ (fun x => hW x i)) (hf _) (hf _)

theorem product_chi (hW : ∀ x i, W x i ∈ Set.Ioo (0:ℝ) 1)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    let K := fun x => bits (W x)
    let P := mix priorLaw K
    kl P (bits (fun _ => t)) ≤ ∑ i,
      P.E (fun y => ((post priorLaw K y).E (fun x => W x i) - t)^2/(t*(1-t))) := by
  intro K P
  let Q : Selection.Dist (I → Bool) := bits (fun _ => t)
  let c := fun i => P.E (fun y => ((post priorLaw K y).E (fun x => W x i) - t)^2/(t*(1-t)))
  have loop (s : Finset I) : ∀ f, Reads s f → (∀ y, 0 < f y) →
      P.E (fun y => log (f y)) ≤ log (Q.E f) + ∑ i ∈ s, c i := by
    induction s using Finset.induction_on with
    | empty =>
      intro g hg _
      have h : g = fun _ => g (fun _ => false) := by
        funext y
        exact hg _ _ (by simp)
      rw [h]; simp
    | @insert i s hi ih =>
      intro g hg hp
      have h := ih _ (reads_avg hg t) (smooth_pos hp i ht)
      have e : Q.E g = Q.E (smooth i t g) := average_bit (fun _ => t) i
        (Set.Ioo_subset_Icc_self ht) g
      have h' : P.E (fun y => log (g y)) ≤ P.E (fun y => log (smooth i t g y)) + c i :=
        one_edge_chi priorLaw hW ht hp i
      rw [sum_insert hi,e]
      linarith
  have hP (y) : 0 < P y := mix_pos priorLaw (K := K) (fun x => bits_pos (hW x)) y
  have hQ (y) : 0 < Q y := bits_pos (w := fun _ => t) (fun _ => ht) y
  have he : Q.E (fun y => P y / Q y) = 1 := by
    unfold Dist.E
    simp only [fun y => mul_div_cancel₀ (P y) (hQ y).ne',Dist.one]
  have h := loop univ (fun y => P y / Q y) (reads_all _) (fun y => div_pos (hP y) (hQ y))
  rw [he,log_one,zero_add] at h
  exact (P.eq (fun y => (log_div (hP y).ne' (hQ y).ne').symm)).trans_le h

/-- Chi-square control by the posterior squared bias, with no factor lost
on passing from the partial posterior to the full posterior. -/
theorem chi_bound (r : I → X → ℝ) (θ : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (hw : ∀ x i, t*(1+θ*r i x) ∈ Set.Ioo (0:ℝ) 1) :
    let K := fun x => bits (fun i => t*(1+θ*r i x))
    let P := mix priorLaw K
    kl P (bits (fun _ => t)) ≤ t*θ^2/(1-t) *
      ∑ i, P.E (fun y => ((post priorLaw K y).E (r i))^2) := by
  intro K P
  refine (product_chi priorLaw hw ht).trans_eq ?_
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← P.left]
  apply P.eq
  intro y
  rw [Dist.left,Dist.add,Dist.const,Dist.left]
  have ht1 := ht.1
  have ht0 := sub_pos.mpr ht.2
  field_simp
  ring

