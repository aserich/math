module
public import ModuleSAT.Condition

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {M N D R : ℕ → ℕ} {u' v' : ℕ → ℝ}
  {f g : Law G → ℝ}

variable [NeZero n]

theorem uniform_at (i : Fin n) : uni n i = 1/(n:ℝ) := by
  change (Fintype.card (Fin n):ℝ)⁻¹ = _
  simp

theorem birthday (k n : ℕ) [NeZero n] :
    1 - k^2 / (n:ℝ) ≤ chance (iid (uni n) k) Function.Injective := by
  let bad (p : Fin k × Fin k) (v : Fin k → Fin n) := p.1 ≠ p.2 ∧ v p.1 = v p.2
  have he (p : Fin k × Fin k) : chance (iid (uni n) k) (bad p) ≤ 1/(n:ℝ) := by
    rcases p with ⟨i,j⟩
    by_cases h : i = j
    · simp [bad,h,chance,mask]
    rw [chance,iid_refresh _ i]
    have hh (v : Fin k → Fin n) :
        ((uni n).E fun x => mask (bad (i,j) (Function.update v i x))) = 1/(n:ℝ) := by
      simp only [bad,ne_eq,h,not_false_eq_true,true_and,Function.update_self,
        Function.update_of_ne (Ne.symm h)]
      rw [Dist.test,uniform_at]
    simp only [hh,Dist.const,le_refl]
  have hu := chance_boole (iid (uni n) k) (F := fun v => ¬Function.Injective v) univ bad (by
    intro v hv
    unfold Function.Injective at hv
    push Not at hv
    obtain ⟨i,j,he,hn⟩ := hv
    exact ⟨(i,j),mem_univ _,hn,he⟩)
  rw [chance_not] at hu
  have hh := hu.trans (sum_le_sum (fun p _ => he p))
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,
    mul_one_div,← sq] at hh
  linarith

def clean (r : Row G F k n) := Function.Injective r.2
def simpleRows (Z : Batch G F k n m) := ∀ i, clean (Z i)

def distinctRow (w : Marks G F k) (n : ℕ) [NeZero n] :=
  given (rowLaw w n) clean

def experiment (w : Marks G F k) (n : ℕ) [NeZero n] (m : ℕ) := iid (distinctRow w n) m

theorem clean_chance (w : Marks G F k) (n : ℕ) [NeZero n] :
    chance (rowLaw w n) clean = chance (iid (uni n) k) Function.Injective := by
  simp only [chance,clean,rowLaw,Dist.prod_E,Dist.const]

theorem clean_lower (w : Marks G F k) :
    1 - k^2/(n:ℝ) ≤ chance (rowLaw w n) clean := by rw [clean_chance];exact birthday _ _

theorem simple_eq (w : Marks G F k) (n : ℕ) [NeZero n] (m : ℕ) :
    chance (draws w n m) simpleRows = chance (rowLaw w n) clean ^ m := iid_every _ _ _

theorem simple_gate (w : Marks G F k) (m : ℕ) (h : 0 < chance (rowLaw w n) clean) :
    experiment w n m = given (draws w n m) simpleRows := iid_given h m

omit [NeZero n] in
theorem gate_limit (w : Marks G F k) (h : Density M t) {b : ℝ} (hb : b < exp (-(t*k^2))) :
    ∀ᶠ n in atTop, 0 < chance (rowLaw w (n+1)) clean ∧
      b < chance (draws w (n+1) (M n)) simpleRows := by
  have hv := qn_vanish.right ((k:ℝ)^2)
  have he := (Real.continuous_exp.tendsto _).comp ((h.q.mul_const ((k:ℝ)^2)).neg)
  simp only [Function.comp_def] at he
  have hf := ((qn_vanish.mul h.q).right ((k:ℝ)^4))
  unfold Vanishes at hf hv
  have hu := he.sub hf
  rw [sub_zero] at hu
  filter_upwards [hv.eventually_lt_const zero_lt_one,hu.eventually_const_lt hb] with n hn ht
  have hh := clean_lower (n := n+1) w
  rw [Nat.cast_succ,div_eq_mul_inv,mul_comm,← one_div] at hh
  have hp := mul_nonneg (qn_pos n).le (sq_nonneg (k:ℝ))
  have hl := (sub_pos.mpr hn).trans_le hh
  refine ⟨hl,?_⟩
  rw [simple_eq]
  refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (sub_pos.mpr hn).le hh (M n))
  have hd := (abs_le.mp (pow_exp hp hn.le (M n))).1
  rw [← mul_assoc] at hd
  linarith

end
end ModuleSAT

