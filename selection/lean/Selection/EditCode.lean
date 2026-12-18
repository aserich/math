module
public import Selection.Entropy

/-! A prefix-code bound on arbitrary finite edit lists, with unbounded length. -/
@[expose] public section
open Real Selection Finset Filter
noncomputable section
namespace Sparse.Edits
variable {A : Type} [Fintype A] [Nonempty A] {M : ℝ}

abbrev Transcript (A : Type) := Σ m : ℕ, Fin m → A

/-- Unary length followed by a uniform symbol for each edit. -/
def code (t : Transcript A) : ℝ := (1/2) * (1/(2*(Fintype.card A:ℝ)))^t.1

def budget (A : Type) [Fintype A] (M : ℝ) :=
  log 2 + M * log (2 * Fintype.card A)

theorem code_pos (t : Transcript A) : 0 < code t := by unfold code; positivity

theorem kraft : HasSum (code (A:=A)) 1 := by
  have ee (m : ℕ) :
      ∑' s : Fin m → A, code ⟨m,s⟩ = (1/2:ℝ) * (1/2:ℝ)^m := by
    rw [tsum_fintype]
    simp only [code,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_pow]
    have hc : (Fintype.card A:ℝ) ≠ 0 := by positivity
    rw [mul_left_comm,← mul_pow]
    congr 2
    field_simp
  have h : HasSum (fun m => ∑' s : Fin m → A, code ⟨m,s⟩) 1 := by
    simp_rw [ee]
    convert! (hasSum_geometric_of_lt_one (r:=(1/2:ℝ))
      (by norm_num) (by norm_num)).mul_left (1/2) using 1
    norm_num
  have hs : Summable (code (A:=A)) :=
    (summable_sigma_of_nonneg fun t => (code_pos t).le).mpr ⟨fun _ => (hasSum_fintype _).summable,h.summable⟩
  exact hs.hasSum_iff.mpr (hs.tsum_sigma.trans h.tsum_eq)

theorem unary_size (t : Transcript A) : -log (code t) = budget A t.1 := by
  rw [code,budget,log_mul (by positivity) (by positivity),Real.log_pow,
    one_div,one_div,log_inv,log_inv]
  ring

theorem mean_cost {Ω : Type} {p : Ω → ℝ} (t : Ω → Transcript A)
    (hp : HasSum p 1) (hm : HasSum (fun i => p i * (t i).1) M) :
    HasSum (fun i => p i * -log (code (t i))) (budget A M) := by
  have h := (hp.mul_right (log 2)).add (hm.mul_right (log (2 * Fintype.card A)))
  rw [one_mul] at h
  exact h.congr_fun fun i => by rw [unary_size,budget,mul_add,mul_assoc]

theorem gibbs_point {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * -log x ≤ x * -log y + (y-x) := by
  rcases hx.eq_or_lt with he|hp
  · rw [← he]; linarith
  have h := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos hy hp)) hp.le
  rw [log_div hy.ne' hp.ne',sub_mul (y/x) 1,div_mul_cancel₀ _ hp.ne'] at h
  linarith

theorem list_entropy {p : Transcript A → ℝ} (hn : ∀ t, 0 ≤ p t) (hp : HasSum p 1)
    (hm : HasSum (fun t => p t * t.1) M) :
    Summable (fun t => p t * -log (p t)) ∧ ∑' t, p t * -log (p t) ≤ budget A M := by
  have h := (mean_cost id hp hm).add (kraft.sub hp)
  rw [sub_self,add_zero] at h
  have hs := h.summable.of_nonneg_of_le (g:=fun t => p t * -log (p t))
    (fun t => mul_nonneg (hn _) (neg_nonneg.mpr (log_nonpos (hn _)
      ((hp.summable.le_tsum t (fun t _ => hn t)).trans_eq hp.tsum_eq))))
    (fun t => gibbs_point (hn t) (code_pos _))
  exact ⟨hs,hasSum_le (fun t => gibbs_point (hn t) (code_pos _)) hs.hasSum h⟩
end Sparse.Edits
