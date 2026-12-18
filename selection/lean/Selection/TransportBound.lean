module
public import Selection.InsertionCoupling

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

variable [NeZero n]
open Sparse.Transport

theorem Bridge.transport_exact (h : Bridge P q b B D) (p : Dist Q)
    (hΨ : Continuous Ψ) (hm : 0 ≤ M) (hf : ∀ z, |Ψ z| ≤ M) (hc : 0 ≤ C)
    (hC : ∀ x y, |Ψ (empirical x,marg x 0) - Ψ (empirical q,y)| ≤ ε + C * changeSize q x y) :
    av (update p (pull P Sum.inr)) (atLaw Ψ (empirical q)) ≤
      av (update (adjoin p q) (pull P Sum.inl)) (inspect Ψ 0) + ε +
      C * (1/((n:ℝ)+1) + 4*(Fintype.card Q:ℝ)*√D) + M * √D := by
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
  linarith

def modulusAt (Ψ : Statistic Q) (ε r : ℝ) :=
  ∀ (μ ν : Trial Q) (p q : Dist Q), wasserstein μ ν + delta p q < r →
    |Ψ (μ,p) - Ψ (ν,q)| ≤ ε

theorem Bridge.transport_one (h : Bridge P q b B D) (p : Dist Q)
    (hΨ : Continuous Ψ) (hm : 0 ≤ M) (hf : ∀ z, |Ψ z| ≤ M)
    (he : 0 < ε) {r : ℝ} (hr : 0 < r) (hun : modulusAt Ψ ε r) :
    av (update p (pull P Sum.inr)) (atLaw Ψ (empirical q)) ≤
      av (update (adjoin p q) (pull P Sum.inl)) (inspect Ψ 0) + ε +
      M * (1+8*Fintype.card Q/r) * (1/((n:ℝ)+1) + √D) := by
  let C := 2*M/r
  have hc : 0 ≤ C := by unfold C; positivity
  have hu : ∀ x y, |Ψ (empirical x,marg x 0) - Ψ (empirical q,y)| ≤
      (ε+C*(1/((n:ℝ)+1))) + C * changeSize q x y := by
    intro x y
    have hu := changeSize_nn q x y
    rcases lt_or_ge (wasserstein (empirical x) (empirical q) + delta (marg x 0) y) r with h1|h1
    · exact (hun _ _ _ _ h1).trans ((le_add_of_nonneg_right (by positivity)).trans
        (le_add_of_nonneg_right (by positivity)))
    have hd : r ≤ 1/((n:ℝ)+1) + changeSize q x y := by
      unfold changeSize
      have hb := old_new q x
      rw [show 2 / ((n:ℝ)+1) = 2 * (1/((n:ℝ)+1)) by ring] at hb
      linarith
    have h2 := mul_le_mul_of_nonneg_left hd hc
    rw [show C*r = 2*M by exact div_mul_cancel₀ _ hr.ne'] at h2
    exact (abs_sub _ _).trans (by linarith [hf (empirical x,marg x 0),hf (empirical q,y)])
  apply (h.transport_exact p hΨ hm hf hc hu).trans
  have hQ : 1 ≤ (Fintype.card Q:ℝ) := by
    have : Nonempty Q := by
      by_contra hn
      have : IsEmpty Q := not_nonempty_iff.mp hn
      simpa using p.one
    exact_mod_cast Fintype.card_pos
  have heq : M*(1+8*Fintype.card Q/r) = M + C*(4*Fintype.card Q) := by
    unfold C
    ring
  rw [heq]
  have hq := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show 2 ≤ 4*(Fintype.card Q:ℝ) by linarith) hc)
    (show (0:ℝ) ≤ 1/((n:ℝ)+1) by positivity)
  have hz : (0:ℝ) ≤ M*(1/((n:ℝ)+1)) := by positivity
  linarith

/-- Two-sided estimate with the numerical coefficient in equation (30). -/
theorem Bridge.wasserstein_bound (h : Bridge P q b B D) (p : Dist Q)
    (hΨ : Continuous Ψ) (hm : 0 ≤ M) (hf : ∀ z, |Ψ z| ≤ M)
    (he : 0 < ε) {r : ℝ} (hr : 0 < r) (hun : modulusAt Ψ ε r) :
    |av (update (adjoin p q) (pull P Sum.inl)) (inspect Ψ 0) -
      av (update p (pull P Sum.inr)) (atLaw Ψ (empirical q))| ≤
      ε + M * (1+8*Fintype.card Q/r) * (1/((n:ℝ)+1) + √D) := by
  let g := fun z => (-1:ℝ)*Ψ z
  have hg (z) : |g z| ≤ M := by simpa [g] using hf z
  have hu : modulusAt g ε r := by
    intro μ ν x y hy
    unfold g
    rw [← mul_sub,abs_mul,abs_neg,abs_one,one_mul]
    exact hun μ ν x y hy
  have h1 := h.transport_one p hΨ hm hf he hr hun
  have h2 := h.transport_one p (show Continuous g from continuous_const.mul hΨ) hm hg he hr hu
  have hi : inspect (n:=n+1) g 0 = fun x => -1 * inspect Ψ 0 x := rfl
  have ha : atLaw g (empirical q) = fun x => -1 * atLaw Ψ (empirical q) x := rfl
  rw [hi,ha,av_left,av_left] at h2
  rw [abs_le]
  constructor <;> linarith
end
end Selection
