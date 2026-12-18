module
public import UE.Bias

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {A M V : Type} [Fintype A] [Fintype M] [Fintype V] {k n m l j : ℕ}
  {a b c t r p s ε δ : ℝ} {P Q : UE.Dist A} {f g : A → ℝ}
variable {W : Rules A M k}
variable [DecidableEq A] [Nonempty V] {z : V → A}
variable [DecidableEq V] [Nonempty A]
variable {S : Finset V} {x : Table V m k}
variable {d : Market k} {Y : Sample V M m k}

omit [Nonempty V] in
theorem hist_uniform (V : Type) [Fintype V] [DecidableEq V] (a : A) :
    (uniformLaw (V → A)).E (fun z =>
      |(hist z a:ℝ) - Fintype.card V*(uniformLaw A) a|) ≤ √(Fintype.card V:ℝ) := by
  let e := (Fintype.equivFin V).symm.arrowCongr (Equiv.refl A)
  have he (z : Config A (Fintype.card V)) : hist (e z) a = hist z a := by
    have hh : (hist (e z) a:ℝ) = hist z a := by
      rw [hist_cast,hist_cast]
      exact (Fintype.equivFin V).sum_comp (fun i => mask (z i = a))
    exact_mod_cast hh
  rw [uniformLaw,← Dist.uniform_comp e]
  change (uniformLaw (Config A (Fintype.card V))).E (fun z => |(hist (e z) a:ℝ) - Fintype.card V*(uniformLaw A) a|) ≤ _
  simp only [he]
  simpa only [iid_uniform] using! hist_error (uniformLaw A) a (Fintype.card V)

theorem skew_average (V A : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype A] [DecidableEq A] [Nonempty A] :
    (uniformLaw (V → A)).E skew * Fintype.card V ≤ Fintype.card A * √(Fintype.card V:ℝ) := by
  have he (z : V → A) : skew z * Fintype.card V =
      ∑ a, |(hist z a:ℝ) - Fintype.card V*(uniformLaw A) a| := by
    rw [skew,diff,Finset.sum_mul]
    apply sum_congr rfl
    intro a _
    conv_lhs => rhs; rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]
    rw [← abs_mul,sub_mul,empirical_count,mul_comm ((uniformLaw A) a)]
  rw [← Dist.right]
  simp only [he,Dist.sum]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun a _ => hist_uniform V (A := A) a)

theorem typical (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      Fintype.card V = n →
      chance (uniformLaw (V → A)) (fun z => radius n < skew z) ≤ ε := by
  filter_upwards [log_size.eventually (eventually_ge_atTop ((Fintype.card A:ℝ)/ε)),
    log_size.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with n hn hl hn0
  intro V _ _ _ hv
  have hr : 0 < radius n := div_pos hl (by positivity)
  refine (markov _ skew_nn hr (fun z h => h.le)).trans ?_
  rw [div_le_iff₀ hr]
  have hh := skew_average V A
  rw [hv] at hh
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < n by positivity)
  refine hh.trans ?_
  have hi := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hn) (sqrt_nonneg (n:ℝ))
  have hs : 0 < √(n:ℝ) := by positivity
  refine hi.trans_eq ?_
  unfold radius
  field_simp
  rw [sq_sqrt (by positivity)]

end
end UE

