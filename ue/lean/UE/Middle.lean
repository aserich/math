module
public import UE.First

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

def cell (z : V → A) := univ.filter (fun v => bin v = bin z)

omit [Nonempty V] in
theorem cell_size (z : V → A) :
    ((cell z).card:ℝ) ≤ exp (UE.entropy (hist z) + Fintype.card A) := by
  let c := smooth (hist z)
  have hc : Code (fun u : V → A => ∑ i, c (u i)) :=
    productCode (D := fun _ => A) (fun _ => c) (fun _ => smoothCode _)
  have hd := hc.restrict (fun u : ↥(cell z) => u.val) Subtype.val_injective
  rw [← Fintype.card_coe]
  apply hd.cardBound
  intro u
  have he : bin u.val = bin z := (mem_filter.mp u.property).2
  rw [hist_counts u.val c,hist_bin he]
  exact smoothBound _

omit [DecidableEq V] [Nonempty A] in
theorem same_bias {u : V → A} (h : bin u = bin z) :
    bias W m u = bias W m z := by
  have he : empirical u = empirical z := by
    apply UE.Dist.ext
    intro a
    rw [empirical_apply,empirical_apply,hist_bin h]
  rw [bias,bias,he]

theorem cell_expect (W : Rules A M k) (hk : 3 ≤ k) (hm : m ≤ Fintype.card V)
    (ht : t ≤ 1) (hq : Fintype.card A*t ≤ 1/8) (z : V → A)
    (hz : radius (Fintype.card V) < skew z) (hu : skew z ≤ t) :
    ∑ y ∈ cell z, (uniformLaw (V → A)) y * bias W m y ≤
      exp (Fintype.card A - radius (Fintype.card V)^2/8*Fintype.card V) := by
  have hl : exp (Fintype.card V*log (Fintype.card A)) = (Fintype.card (V → A):ℝ) := by
    rw [exp_nat_mul,exp_log (by positivity),Fintype.card_fun,Nat.cast_pow]
  have hi (y : V → A) (hy : y ∈ cell z) :
      uniformLaw (V → A) y * bias W m y =
      exp (-(Fintype.card V*log (Fintype.card A))) * bias W m z := by
    rw [exp_neg,hl,same_bias (mem_filter.mp hy).2]
    rfl
  rw [sum_congr rfl hi,sum_const,nsmul_eq_mul]
  have hh := moderate_bias W hk hm hu ht hq
  refine (mul_le_mul (cell_size z)
    (mul_le_mul_of_nonneg_left hh (exp_pos _).le)
    (mul_nonneg (exp_pos _).le (bias_nn ..)) (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_add,exp_le_exp]
  have he := deficit_lower z
  rw [deficit,hist_total] at he
  have h' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (radius_nn _) hz.le 2)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card V))
  linarith only [he,h']

theorem middle_estimate (W : Rules A M k) (hk : 3 ≤ k) (ht : t ≤ 1)
    (hq : Fintype.card A*t ≤ 1/8) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      Fintype.card V = n → ∀ {m}, m ≤ n →
      (game W V m).E (sliceCount W (fun z => radius n < skew z ∧ skew z ≤ t)) ≤ ε := by
  filter_upwards [window_small (Fintype.card A) he] with n hh
  intro V _ _ _ hn m hm
  subst n
  let G (z : V → A) := radius (Fintype.card V) < skew z ∧ skew z ≤ t
  let U := uniformLaw (V → A)
  have hu := categories bin G (fun z => U z * bias W m z)
    (fun z => mul_nonneg (U.nn _) (bias_nn ..)) (exp_pos _).le
    (fun z hz => cell_expect W hk hm ht hq z hz.1 hz.2)
  rw [bin_card,← exp_add] at hu
  rw [slice_full,Dist.E]
  refine le_trans (le_of_eq ?_) (hu.trans (le_trans (le_of_eq ?_) hh))
  · exact sum_congr rfl fun z _ => mul_left_comm ..
  congr 1
  ring

end
end UE

