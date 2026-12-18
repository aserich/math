module
public import UE.Replica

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

def collision (P : UE.Dist A) := P.E fun u => P.E fun v => mask (u = v)

omit [DecidableEq A] [Nonempty A] in
theorem collision_sq (P : UE.Dist A) : collision P = ∑ a, P a ^ 2 := by
  classical
  simp [collision,Dist.E,sq,mask_def,mul_ite]

omit [DecidableEq A] in
theorem collision_diff (P : UE.Dist A) :
    (diff P (uniformLaw A)/2)^2 ≤
      Fintype.card A * (collision P - (Fintype.card A:ℝ)⁻¹) := by
  let c := (Fintype.card A:ℝ)⁻¹
  have he : c^2 * Fintype.card A = c := by unfold c;field_simp
  have hq : (∑ a, (P a - c)^2) = collision P - c := by
    rw [collision_sq]
    simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
      ← Finset.sum_mul,← Finset.mul_sum,P.one]
    linarith only [he]
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun _ : A => (1:ℝ)) (fun a => |P a - c|)
  simp only [one_mul,one_pow,sq_abs,sum_const,card_univ,nsmul_eq_mul,mul_one,hq] at hc
  change (diff P (uniformLaw A)/2)^2 ≤ (Fintype.card A:ℝ) * (collision P-c)
  refine le_trans ?_ hc
  change (diff P (uniformLaw A)/2)^2 ≤ diff P (uniformLaw A)^2
  nlinarith only [sq_nonneg (diff P (uniformLaw A))]

def agreement (z w : V → A) := chance (uniformLaw V) fun i => z i = w i

omit [DecidableEq V] in
theorem agree_uniform (z w : V → A) :
    agreement z w - (Fintype.card A:ℝ)⁻¹ ≤ skew (couple z w) := by
  let F (u : A × A) := mask (u.1 = u.2)
  have he : (uniformLaw (A × A)).E F = (Fintype.card A:ℝ)⁻¹ := by
    rw [uniformLaw,Dist.uniform_E,Fintype.sum_prod_type,Fintype.card_prod]
    simp [F,mask_def]
  have hh := diff_test (empirical (couple z w)) (uniformLaw (A × A))
    (f := F) (fun _ => ⟨mask_nn _,mask_le _⟩)
  rw [he,empirical,Dist.image_E] at hh
  exact (le_abs_self _).trans hh

omit [DecidableEq A] [Fintype A] [Nonempty A] [DecidableEq V] in
theorem agreement_power (z w : V → A) (l : ℕ) :
    (iid (uniformLaw V) l).E (fun I => mask (z ∘ I = w ∘ I)) = agreement z w ^ l := by
  simp only [funext_iff,Function.comp_apply,mask_all]
  exact iid_mult _ (fun i => mask (z i = w i)) _

omit [DecidableEq V] in
theorem agreement_bound (z w : V → A) (l : ℕ) :
    agreement z w ^ l ≤ (Fintype.card (Config A l):ℝ)⁻¹ +
      l*radius (Fintype.card V) + mask (radius (Fintype.card V) < skew (couple z w)) := by
  have hc : agreement z w ∈ Set.Icc (0:ℝ) 1 := ⟨chance_nn ..,chance_le ..⟩
  have hu : (Fintype.card A:ℝ)⁻¹ ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity,inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos)⟩
  have hr := radius_nn (Fintype.card V)
  by_cases h : radius (Fintype.card V) < skew (couple z w)
  · rw [keep h]
    exact (pow_le_one₀ hc.1 hc.2).trans (le_add_of_nonneg_left (by positivity))
  rw [drop h,add_zero,Fintype.card_pi_const,Nat.cast_pow,← inv_pow]
  exact power_cost l hc hu ((agree_uniform z w).trans (le_of_not_gt h)) hr

end
end UE

