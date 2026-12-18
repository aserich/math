import BernLocal
open Selection Real Finset Filter Topology
noncomputable section
namespace Sparse.Edges
variable {S J : Type} [Fintype S] [Fintype J] [DecidableEq J] {L K : Rate S} {w u : S → ℝ} {a b e : ℝ}

theorem bit_ct (w : S → ℝ) : Continuous (fun p : Selection.Dist S => bitEntropy p w) := by
  by_cases hn : Nonempty S
  · let r := Dist.uniform S
    have hc (v : S → ℝ) : Continuous fun p : Selection.Dist S =>
        weighted p entropy ((p : S → ℝ) * v) := by
      simp_rw [fun p : Selection.Dist S => weighted_indep p r entropy ((p : S → ℝ) * v)]
      exact (weighted_ct r entropy_ct).comp (continuous_subtype_val.mul continuous_const)
    exact (hc w).add (hc (1-w))
  · apply continuous_iff_continuousAt.mpr
    intro x
    have : IsEmpty S := not_nonempty_iff.mp hn
    have := x.one
    simp at this

theorem bit_add (p : Selection.Dist S) (hu : 0 ≤ u) (hw : 0 ≤ w) :
    weighted p (fun q => weighted q entropy ((q : S → ℝ) * w)) u =
      weighted p entropy (u * w) := by
  rw [weighted_eq _ _ hu,weighted_indep (posterior p u) p]
  rw [← weighted_scale p entropy (mul_nonneg (posterior p u).nn hw) (total_nn hu),
      ← smul_mul_assoc,post_decomp p hu]

theorem replace_one (p : Selection.Dist S) (hu : 0 ≤ u)
    (r : Valid L b) (s : Valid K b) (hw : 0 ≤ w) (hw' : 0 ≤ 1-w)
    (h : ∀ q : Selection.Dist S, |av (update q L) entropy - bitEntropy q w| ≤ e) :
    |observe (L+K) (weighted p entropy) u -
      (observe K (weighted p entropy) (u*w) + observe K (weighted p entropy) (u*(1-w)))| ≤
      total u * e := by
  have hc : Continuous (fun q => av (update q L) entropy) := (av_ct entropy_ct).comp r.update_ct
  have he (v : S → ℝ) (hv : 0 ≤ v) :
      weighted p (fun q => bitEntropy q w) v =
        weighted p entropy (v*w) + weighted p entropy (v*(1-w)) := by
    unfold bitEntropy
    simp only [weighted_add,bit_add _ hv hw,bit_add _ hv hw']
  have ht := growth_weighted p entropy_ct
  have he' : observe K (weighted p (fun q => bitEntropy q w)) u =
      observe K (weighted p entropy) (u*w) + observe K (weighted p entropy) (u*(1-w)) := by
    rw [observe_translated K _ u w, observe_translated K _ u (1-w),
        ← s.observe_add (ht.translated w) (ht.translated (1-w))]
    exact s.observe_eq (growth_weighted p (bit_ct w)) ((ht.translated w).add
      (ht.translated (1-w))) hu he
  rw [← he',add_comm L K,(s.plus r).pay_decomp p hu entropy_ct,
    s.pay_decomp p hu (bit_ct w),weighted_eq _ _ hu,weighted_eq _ _ hu,
    s.tower r _ entropy_ct,← mul_sub,abs_mul,abs_of_nonneg (total_nn hu),
    ← av_sub _ hc (bit_ct w)]
  exact mul_le_mul_of_nonneg_left (av_bound _ (hc.sub (bit_ct w)) h) (total_nn hu)

def bern (p : Selection.Dist S) (u : S → ℝ) (W : J → S → ℝ) :=
  ∑ y : J → Bool, weighted p entropy (fun x => u x *
    ∏ j, if y j then W j x else 1 - W j x)

theorem bern_succ (p : Selection.Dist S) (u : S → ℝ) {m : ℕ} (W : Fin (m+1) → S → ℝ) :
    bern p u W = bern p (u * W 0) (fun i : Fin m => W i.succ) +
      bern p (u * (1-W 0)) (fun i : Fin m => W i.succ) := by
  unfold bern
  rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Bool)).sum_comp,Fintype.sum_prod_type,
     Fintype.sum_bool]
  simp [Fin.consEquiv,Fin.prod_univ_succ,mul_assoc]

theorem hybrid (p : Selection.Dist S) (hu : 0 ≤ u)
    (hb : 1 ≤ b) {m : ℕ} (L : Fin m → Rate S) (W : Fin m → S → ℝ)
    (hl : ∀ i, Valid (L i) b) (hw : ∀ i, 0 ≤ W i) (hw' : ∀ i, 0 ≤ 1-W i)
    (h : ∀ i (q : Selection.Dist S), |av (update q (L i)) entropy - bitEntropy q (W i)| ≤ e) :
    |observe (∑ i, L i) (weighted p entropy) u - bern p u W| ≤ total u * (m * e) := by
  induction m generalizing u with
  | zero => simp [bern]
  | succ m ih =>
    let K := ∑ i : Fin m, L i.succ
    have hs : Valid K b := valid_sum _ hb fun i _ => hl _
    rw [Fin.sum_univ_succ,bern_succ]
    have h1 := replace_one p hu (hl 0) hs (hw 0) (hw' 0) (h 0)
    have h2 := ih (mul_nonneg hu (hw 0)) (fun i => L i.succ) (fun i => W i.succ)
      (fun i => hl _) (fun i => hw _) (fun i => hw' _) (fun i => h _)
    have h3 := ih (mul_nonneg hu (hw' 0)) (fun i => L i.succ) (fun i => W i.succ)
      (fun i => hl _) (fun i => hw _) (fun i => hw' _) (fun i => h _)
    have ht : total (u * W 0) + total (u * (1 - W 0)) = total u := by
      simp only [total,Pi.mul_apply,Pi.sub_apply,Pi.one_apply,mul_sub,mul_one,sum_sub_distrib]
      ring
    unfold K at h1
    rw [Nat.cast_succ,abs_le]
    constructor <;> linarith only [(abs_le.mp h1).1,(abs_le.mp h1).2,(abs_le.mp h2).1,
      (abs_le.mp h2).2,(abs_le.mp h3).1,(abs_le.mp h3).2,congrArg (· * (m*e)) ht]

theorem hybrid_all (p : Selection.Dist S) (hb : 1 ≤ b) (L : J → Rate S) (W : J → S → ℝ)
    (hl : ∀ i, Valid (L i) b) (hw : ∀ i, 0 ≤ W i) (hw' : ∀ i, 0 ≤ 1-W i)
    (h : ∀ i (q : Selection.Dist S), |av (update q (L i)) entropy - bitEntropy q (W i)| ≤ e) :
    |av (update p (∑ i, L i)) entropy - bern p p W| ≤ Fintype.card J * e := by
  classical
  let f := (Fintype.equivFin J).symm
  have hh := hybrid p p.nn hb (L ∘ f) (W ∘ f) (fun _ => hl _)
    (fun _ => hw _) (fun _ => hw' _) (fun _ => h _)
  have he : bern p p (W ∘ f) = bern p p W := by
    unfold bern
    apply Fintype.sum_equiv (f.arrowCongr (Equiv.refl Bool))
    intro y
    congr 1
    funext x
    congr 1
    apply Fintype.prod_equiv f
    intro i
    simp
  rw [he,total_dist,one_mul] at hh
  rw [(valid_sum _ hb (fun i _ => hl i)).update_test p entropy_ct,← f.sum_comp L]
  exact hh
end Sparse.Edges
