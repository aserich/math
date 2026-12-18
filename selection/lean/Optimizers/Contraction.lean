module
public import Optimizers.LogCoordinates

@[expose] public section
namespace Selection.Optimizers
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L K : Rate Q} {μ ν : Trial Q} {v : Q → ℝ}
variable {N m : ℕ} {h δ s ε T z r opt : ℝ} {Ψ : Statistic Q}
variable {J : Type} [Fintype J] {V : J → Q → ℝ}

variable [Nonempty Q] {θ : ℝ}

omit [Nonempty Q] in
theorem centered (p : Dist Q) : ∑ i, direction p i = 0 := by
  simp only [direction,sum_sub_distrib,← mul_sum,show ∑ i, p i = 1 from p.2.2,mul_one,sum_const,card_univ,nsmul_eq_mul]
  ring

omit [Nonempty Q] in
theorem normalized (p : Dist Q) (θ : ℝ) :
    ∑ i, message θ p i = (Fintype.card Q:ℝ) := by
  simp [message,sum_add_distrib,← mul_sum,centered]

theorem Stable.contract (g : Stable μ L θ b) (h : Reached (av μ) p) :
    ∃ q, Reached (av μ) q ∧ ∀ i, direction q i = θ * direction p i := by
  obtain ⟨r,hp⟩ := g.report p h
  let v := fun i => log (message θ p i)
  have he (i) : exp (v i) = message θ p i := exp_log (hp i)
  have hw : weight v = ↑(Fintype.card Q) := by simp only [weight,he,normalized]
  refine ⟨soft v,g.all_lists (one_log r hp),?_⟩
  intro i
  change (Fintype.card Q:ℝ) * (exp (v i) / weight v) - 1 = _
  rw [hw,he,mul_div_cancel₀ _ (by positivity),message]
  ring

theorem Stable.signal (g : Stable μ L θ b) (h : Reached (av μ) p) (n : ℕ) :
    ∃ q, Reached (av μ) q ∧ ∀ i, direction q i = θ^n * direction p i := by
  induction n with
  | zero => exact ⟨p,h,by simp⟩
  | succ n ih =>
    obtain ⟨q,hq,he⟩ := ih
    obtain ⟨r,hr,hf⟩ := g.contract hq
    refine ⟨r,hr,fun i => ?_⟩
    rw [hf,he,pow_succ',mul_assoc]

theorem Stable.report_sequence (g : Stable μ L θ b) (h : Reached (av μ) p) (n : ℕ) :
    (fun i => log (1 + (θ^2)^(n+1)*direction p i)) ∈ logs L := by
  obtain ⟨q,hq,he⟩ := g.signal h (2*n+1)
  have hm : (fun i => 1 + (θ^2)^(n+1)*direction p i) = message θ q := by
    funext i
    rw [message,he,← mul_assoc,← pow_succ',← pow_mul,show 2*(n+1) = 2*n+1+1 by omega]
  exact (show (fun i => log (1+(θ^2)^(n+1)*direction p i)) = fun i => log (message θ q i)
    from congrArg (fun f i => log (f i)) hm).symm ▸ one_log (g.report q hq).1 (g.report q hq).2

end
end Selection.Optimizers
