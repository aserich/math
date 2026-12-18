module
public import Selection.Residual

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L : Rate Q} {R : Rate (Config Q n)}
variable {q : Dist (Config Q n)} {ρ : Trial (Config Q n)} {v : Q → ℝ}
variable {K : Rate Q} {N m d : ℕ} {h δ s : ℝ}
variable {U : Rate (Config Q (n+1))} {T B : ℝ}
variable {P : Rate (Copies Q n)} {F : Config Q n → ℝ} {c : Q}
variable {w : Copies Q n → ℝ}
variable {ε : ℝ} {Ψ : Statistic Q} {μ : Trial Q}

def atLaw (Ψ : Statistic Q) (μ : Trial Q) (p : Dist Q) := Ψ (μ,p)
def inspect [NeZero n] (Ψ : Statistic Q) (i : Fin n) (q : Dist (Config Q n)) :=
  Ψ (empirical q,marg q i)

theorem atLaw_ct (h : Continuous Ψ) (μ : Trial Q) : Continuous (atLaw Ψ μ) :=
  h.comp (continuous_const.prodMk continuous_id)

theorem inspect_ct [NeZero n] (h : Continuous Ψ) (i : Fin n) : Continuous (inspect Ψ i) :=
  h.comp (empirical_ct.prodMk (marg_ct i))

theorem test_shift {x y a b e C : ℝ} (hx : 0 ≤ x) (hb : |b| ≤ C)
    (hh : |a-b| ≤ e) : y*b ≤ x*a + x*e + C*|x-y| := by
  have he := mul_le_mul_of_nonneg_left (abs_le.mp hh).1 hx
  have hl : (y-x)*b ≤ C*|x-y| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_sub_comm y,mul_comm]
    exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  linarith

variable [NeZero n]

theorem test_pointwise
    (p : Dist Q) (q : Dist (Config Q n))
    (hf : ∀ z, |Ψ z| ≤ M) (hc : 0 ≤ C)
    (hC : ∀ x y, |Ψ (empirical x,marg x 0) - Ψ (empirical q,y)| ≤
      ε + C * changeSize q x y) (hw : 0 ≤ w) :
    readTest p ideal (atLaw Ψ (empirical q)) w ≤
      readTest (adjoin p q) Sum.inl (inspect Ψ 0) w +
      (ε * newLik p q w + C * residual p q w) + M * likError p q w := by
  rw [readTest_eq _ _ _ hw,readTest_eq _ _ _ hw]
  change msgLik p w * Ψ (empirical q,msgPost p w) ≤
    newLik p q w * Ψ (empirical (newPost p q w),marg (newPost p q w) 0) + _ + _
  refine (test_shift (y := msgLik p w) (new_nn p q hw) (hf _) (hC (newPost p q w) (msgPost p w))).trans ?_
  refine add_le_add (add_le_add le_rfl ?_) le_rfl
  rw [mul_add,mul_comm _ ε,mul_left_comm _ C]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (residual_bound _ _ hw) hc)

theorem Bridge.transport (h : Bridge P q b B D) (p : Dist Q)
    (hΨ : Continuous Ψ) (hm : 0 ≤ M) (hf : ∀ z, |Ψ z| ≤ M) (hc : 0 ≤ C)
    (hC : ∀ x y, |Ψ (empirical x,marg x 0) - Ψ (empirical q,y)| ≤ ε + C * changeSize q x y) :
    av (update p (pull P Sum.inr)) (atLaw Ψ (empirical q)) ≤
      av (update (adjoin p q) (pull P Sum.inl)) (inspect Ψ 0) + ε +
      (C*(1+4*Fintype.card Q)+M) * (1/((n:ℝ)+1) + √D) := by
  have r := h.valid
  have h1 := test_growth p (ideal (n := n)) (atLaw_ct hΨ (empirical q))
  have h2 := test_growth (adjoin p q) (Sum.inl (β := Q)) (inspect_ct hΨ 0)
  have h3 := (new_mod p q).growth.left ε
  have h4 := (residual_mod p q).growth.left C
  have h5 := (likError_mod p q).growth.left M
  have he := r.ref_le h1 ((h2.add (h3.add h4)).add h5)
    (fun _ hw => test_pointwise p q hf hc hC hw)
  rw [r.ref_add (h2.add (h3.add h4)) h5,r.ref_add h2 (h3.add h4),r.ref_add h3 h4,
    r.ref_left (new_mod _ _).ct,r.ref_left (residual_mod _ _).ct,
    r.ref_left (likError_mod _ _).ct,h.new_mean] at he
  rw [ref_update r p Sum.inr (atLaw_ct hΨ _),ref_update r (adjoin p q) Sum.inl (inspect_ct hΨ _)]
  refine he.trans ?_
  have hi := mul_le_mul_of_nonneg_left (h.residual_le p) hc
  have hj := mul_le_mul_of_nonneg_left (h.likError_le p) hm
  have hw : 0 ≤ C * √D := by positivity
  have hk : 0 ≤ (C * (4*Fintype.card Q) + M) * (1 / ((n:ℝ)+1)) := by positivity
  linarith

omit [NeZero n] in
theorem test_transport (hΨ : Continuous Ψ) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) [NeZero n] {q : Dist (Config Q n)} {P : Rate (Copies Q n)}
      {b B D : ℝ}, Bridge P q b B D → ∀ p : Dist Q,
    av (update p (pull P Sum.inr)) (atLaw Ψ (empirical q)) ≤
      av (update (adjoin p q) (pull P Sum.inl)) (inspect Ψ 0) +
      ε + C * (1/((n:ℝ)+1) + √D) := by
  obtain ⟨C,hc,h⟩ := statistic_change hΨ he
  obtain ⟨M,hm,hf⟩ := ct_bounded hΨ
  exact ⟨C*(1+4*Fintype.card Q)+M,by positivity,fun n _ q _ _ _ _ b p => b.transport p hΨ hm hf hc (h n q)⟩

end
end Selection

