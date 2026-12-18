module
public import Selection.Pull

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L : Rate Q} {R : Rate (Config Q n)}
variable {q : Dist (Config Q n)} {ρ : Trial (Config Q n)} {v : Q → ℝ}
variable {K : Rate Q} {N m d : ℕ} {h δ s : ℝ}

def adjoin (p : Dist Q) (q : Dist (Config Q n)) : Dist (Config Q (n+1)) :=
  (p.prod q).image fun w => Fin.cons w.1 w.2

def old (z : Config Q (n+1)) : Config Q n := Fin.tail z
def fresh (z : Config Q (n+1)) : Q := z 0

omit [Fintype Q] in
@[simp] theorem old_cons (x : Q) (z : Config Q n) : old (Fin.cons x z) = z :=
  by ext i; simp [old,Fin.tail]
omit [Fintype Q] in
@[simp] theorem fresh_cons (x : Q) (z : Config Q n) : fresh (Fin.cons x z) = x :=
  by simp [fresh]

theorem adjoin_E (p : Dist Q) (q : Dist (Config Q n)) (f : Config Q (n+1) → ℝ) :
    (adjoin p q).E f = p.E fun x => q.E fun z => f (Fin.cons x z) := by
  rw [adjoin,Dist.image_E,Dist.prod_E]

theorem adjoin_ct (p : Dist Q) : Continuous (adjoin (n := n) p) :=
  (Dist.image_ct _).comp (Dist.prod_ct continuous_const continuous_id)

theorem adjoin_iid (p : Dist Q) (n : ℕ) : adjoin p (iid p n) = iid p (n+1) :=
  Dist.ext_E fun _ => (adjoin_E _ _ _).trans (iid_succ _ _ _).symm

@[simp] theorem adjoin_old (p : Dist Q) (q : Dist (Config Q n)) :
    (adjoin p q).image old = q := by
  apply Dist.ext_E
  intro f
  simp only [Dist.image_E,adjoin_E,old_cons,Dist.const]

@[simp] theorem adjoin_fresh (p : Dist Q) (q : Dist (Config Q n)) :
    (adjoin p q).image fresh = p := by
  apply Dist.ext_E
  intro f
  simp only [Dist.image_E,adjoin_E,fresh_cons,Dist.const]

theorem adjoin_ev (p : Dist Q) (q : Dist (Config Q n)) (v : Config Q n → ℝ) :
    (adjoin p q).E (v ∘ old) = q.E v :=
  ((adjoin p q).image_E old v).symm.trans (by rw [adjoin_old])

theorem adjoin_post (p : Dist Q) (q : Dist (Config Q n)) {v : Config Q n → ℝ}
    (hv : 0 ≤ v) (hp : 0 < q.E v) :
    posterior (adjoin p q) ((adjoin p q : Config Q (n+1) → ℝ) * (v ∘ old)) =
      adjoin p (posterior q ((q : Config Q n → ℝ) * v)) := by
  apply Dist.ext_E
  intro f
  apply mul_left_cancel₀ hp.ne'
  conv_lhs => lhs; rw [← adjoin_ev p q v]
  rw [post_E_mul _ (show 0 ≤ v ∘ old from fun z => hv (old z)),adjoin_E,adjoin_E,← Dist.left]
  apply p.eq
  intro x
  rw [post_E_mul _ hv]
  simp only [Function.comp_apply,old_cons]

theorem adjoin_weight (p : Dist Q) (q : Dist (Config Q n)) {v : Config Q n → ℝ}
    (hv : 0 ≤ v) (f : Dist (Config Q (n+1)) → ℝ) :
    weighted (adjoin p q) f ((adjoin p q : Config Q (n+1) → ℝ) * (v ∘ old)) =
      weighted q (fun x => f (adjoin p x)) ((q : Config Q n → ℝ) * v) := by
  rw [weighted_eq _ _ (mul_nonneg (adjoin p q).nn (show 0 ≤ v ∘ old from fun z => hv (old z))),
    weighted_eq _ _ (mul_nonneg q.nn hv)]
  change (adjoin p q).E (v ∘ old) * _ = q.E v * _
  rw [adjoin_ev]
  rcases (q.nonneg hv).eq_or_lt with he|he
  · rw [← he,zero_mul,zero_mul]
  rw [adjoin_post p q hv he]

theorem Valid.adjoin_update (r : Valid R b) (p : Dist Q) (q : Dist (Config Q n))
    {f : Dist (Config Q (n+1)) → ℝ} (hf : Continuous f) :
    av (update (adjoin p q) (Selection.pull R old)) f =
      av (update q R) (fun x => f (adjoin p x)) := by
  have hc : Continuous fun x => f (adjoin p x) := hf.comp (adjoin_ct p)
  rw [(r.pull old).update_test _ hf,r.update_test _ hc]
  exact r.pull_eq _ _ _ (weighted_ct _ hf) (weighted_ct _ hc) fun _ hv =>
    adjoin_weight p q hv _

theorem Valid.adjoin_cost (r : Valid R b) (p : Dist Q) (q : Dist (Config Q n))
    {K : Rate (Config Q (n+1))} (l : Valid K a) :
    cost (adjoin p q) (Selection.pull R old + K) =
      cost q R + av (update q R) (fun x => cost (adjoin p x) K) := by
  rw [(r.pull old).cost_rate l,r.pull_cost,adjoin_old,r.adjoin_update p q l.cost_ct]

end
end Selection

