module
public import ModuleSAT.Window

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F : Type} [AddCommGroup G] [AddCommGroup F] [Fintype G] [Fintype F]
  {k : ℕ} {p : Dist (G →+ F)} {q : Dist F} {w : Marks G F k} {n m h l j v : ℕ}
  {A B C : Instance G F k n m} {S T R : Finset (Fin m)} {r : Fin m}
  {J L : Finset (Finset (Fin m))} {V : Finset (Fin n)} {a b t u ε δ : ℝ}
  {M N : ℕ → ℕ} {u' v' : ℕ → ℝ} {c : ℝ}

theorem binomial_limit (j : ℕ) (hg : Tendsto u' atTop atTop)
    (hc : Tendsto (fun n => (M n:ℝ) / u' n) atTop (𝓝 c)) :
    Tendsto (fun n => ((M n).choose j:ℝ) / u' n ^ j) atTop (𝓝 (c^j / j.factorial)) := by
  have hn : 0 ≤ c := ge_of_tendsto hc (by
    filter_upwards [hg.eventually (eventually_ge_atTop 0)] with n hn
    exact div_nonneg (by positivity) hn)
  have he (i : ℕ) : Tendsto (fun n => ((M n - i:ℕ):ℝ) / u' n) atTop (𝓝 c) := by
    have hh := (hc.sub (tendsto_const_nhds (x := (i:ℝ)) |>.div_atTop hg)).max
      (tendsto_const_nhds (x := 0))
    rw [sub_zero,max_eq_left hn] at hh
    refine hh.congr' ?_
    filter_upwards [hg.eventually (eventually_ge_atTop 0)] with n hu
    change max ((M n:ℝ)/u' n - i/u' n) 0 = _
    rw [← sub_div,← zero_div (u' n),max_div_div_right hu]
    rcases le_total i (M n) with hi|hi
    · rw [Nat.cast_sub hi,max_eq_left (sub_nonneg.mpr (by exact_mod_cast hi))]
    rw [Nat.sub_eq_zero_of_le hi,Nat.cast_zero,max_eq_right (sub_nonpos.mpr (by exact_mod_cast hi))]
  have hh := (tendsto_finsetProd (range j) (fun i _ => he i)).div_const (j.factorial:ℝ)
  simp only [prod_div_distrib,← Nat.cast_prod,← Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,prod_const,card_range] at hh
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  have hf : (j.factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
  rw [mul_div_assoc, mul_div_cancel_left₀ _ hf]

theorem standard_binomial (j : ℕ) :
    Tendsto (fun n : ℕ => ((n+1).choose j:ℝ) / (n+1:ℝ)^j) atTop (𝓝 (1/j.factorial:ℝ)) := by
  simpa only [one_pow] using binomial_limit (M := fun n => n+1) (c := 1) j dimension_grows (by
    simp [div_self,show ∀ n : ℕ, (n+1:ℝ) ≠ 0 from fun _ => by positivity])

theorem Window.binomial (hc : Window M l c) (hl : 2 ≤ l) (j : ℕ) :
    Tendsto (fun n => ((M n).choose j:ℝ) / treeScale l n ^ j) atTop (𝓝 (c^j/j.factorial)) :=
  binomial_limit _ (scale_grows hl) hc

end
end ModuleSAT

