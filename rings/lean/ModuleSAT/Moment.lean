module
public import ModuleSAT.Limit

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  {p q : Dist X} {r : Dist Y} {a b c s t u ε δ : ℝ} {n m k l d j : ℕ}

theorem Dist.exp_bound (p : Dist X) {f : X → ℝ} (h : ∀ i j, |f i - f j| ≤ b)
    (hs : |s| * b ≤ 1) :
    (p.E fun i => exp (s*f i)) ≤ exp (s*p.E f + (s*b)^2) := by
  have he (i : X) : exp (s*f i) ≤ exp (s*p.E f)*(1+s*(f i-p.E f)+(s*b)^2) := by
    have hh : |f i-p.E f| ≤ b := by
      have hm := p.abs_bound (f := fun j => f i - f j) (h i)
      rwa [p.sub,p.const] at hm
    have hl : |s*(f i-p.E f)| ≤ |s| * b := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)
    have hu := _root_.abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hl.trans hs))
    have hh' := pow_le_pow_left₀ (abs_nonneg _) hl 2
    rw [sq_abs,mul_pow |s| b,sq_abs,← mul_pow] at hh'
    rw [show s*f i = s*p.E f + s*(f i-p.E f) from by ring,Real.exp_add]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  apply le_trans (p.mono he)
  rw [Dist.left,Dist.add,Dist.add,Dist.const,Dist.left,Dist.sub,Dist.const,Dist.const,
    sub_self,mul_zero,add_zero,Real.exp_add]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ((s*b)^2)]) (Real.exp_pos _).le

theorem iid_moment (p : Dist X) {f : Config X m → ℝ}
    (h : ∀ z i x, |f z - f (Function.update z i x)| ≤ b)
    (hs : |s| * b ≤ 1) :
    ((iid p m).E fun z => exp (s*f z)) ≤ exp (s*(iid p m).E f + m*(s*b)^2) := by
  induction m with
  | zero => simp [iid_zero]
  | succ m ih =>
    let g (x : X) := (iid p m).E fun z => f (Fin.cons x z)
    have hh (x y : X) : |g x - g y| ≤ b := by
      unfold g
      rw [← Dist.sub]
      apply Dist.abs_bound
      intro z
      simpa only [Fin.update_cons_zero] using h (Fin.cons x z) 0 y
    have he (x : X) := ih (f := fun z => f (Fin.cons x z))
      (fun z i y => by simpa only [Fin.cons_update] using h (Fin.cons x z) i.succ y)
    rw [iid_succ,iid_succ]
    apply le_trans (p.mono he)
    change (p.E fun x => exp (s*g x + m*(s*b)^2)) ≤ exp (s*p.E g + ↑(m+1:ℕ)*(s*b)^2)
    simp only [Real.exp_add,Dist.right]
    refine le_trans (mul_le_mul_of_nonneg_right (p.exp_bound hh hs) (Real.exp_pos _).le) ?_
    rw [← Real.exp_add,← Real.exp_add,Nat.cast_succ]
    exact le_of_eq (congrArg _ (by ring))

theorem iid_tails (p : Dist X) {f : Config X m → ℝ}
    (h : ∀ z i x, |f z - f (Function.update z i x)| ≤ b)
    (hs : 0 < s) (hb : s*b ≤ 1) (t : ℝ) :
    chance (iid p m) (fun z => t ≤ |f z - (iid p m).E f|) ≤
      2 * exp (m*(s*b)^2 - s*t) := by
  let P := iid p m
  have he : chance P (fun z => t ≤ f z - P.E f) ≤ exp (m*(s*b)^2 - s*t) := by
    have hh := markov (F := fun z => t ≤ f z - P.E f) P
      (f := fun z => exp (s*f z)) (fun _ => (Real.exp_pos _).le) (Real.exp_pos (s*(P.E f+t)))
      (fun z hz => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hs.le))
    apply le_trans hh
    rw [div_le_iff₀ (Real.exp_pos _),← Real.exp_add,show
      m*(s*b)^2-s*t+s*(P.E f+t) = s*P.E f+m*(s*b)^2 from by ring]
    exact iid_moment p h ((congrArg (· * b) (abs_of_pos hs)).le.trans hb)
  have he' : chance P (fun z => t ≤ P.E f - f z) ≤ exp (m*(s*b)^2 - s*t) := by
    have hh := markov (F := fun z => t ≤ P.E f - f z) P
      (f := fun z => exp (-s*f z)) (fun _ => (Real.exp_pos _).le) (Real.exp_pos (-s*(P.E f-t)))
      (fun z hz => Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith) (neg_nonpos.mpr hs.le)))
    apply le_trans hh
    rw [div_le_iff₀ (Real.exp_pos _),← Real.exp_add,show
      m*(s*b)^2-s*t+-s*(P.E f-t) = -s*P.E f+m*(-s*b)^2 from by ring]
    exact iid_moment p h (by rw [abs_neg,abs_of_pos hs];exact hb)
  rw [two_mul]
  refine le_trans ?_ ((chance_pair P _ _).trans (add_le_add he he'))
  apply chance_mono
  intro z hz
  rw [le_abs] at hz
  rcases hz with hh|hh
  · exact .inl hh
  exact .inr (by unfold P;linarith)

end
end ModuleSAT

