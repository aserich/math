module
public import UE.Tensor

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {A M V : Type} [Fintype A] [Fintype M] [Fintype V] {k n m l j : ℕ}
  {a b c t r p s ε δ : ℝ} {P Q : UE.Dist A} {f g : A → ℝ}

structure Rules (A M : Type) [Fintype M] (k : ℕ) where
  law : UE.Dist M
  test : M → Row A k → Prop
  ue : ∀ s, Complete (test s)

namespace Rules

def pair (W : Rules A M k) : Rules (A × A) M k :=
  ⟨W.law, fun s => doubled (W.test s), fun s => (W.ue s).doubled_ok⟩

def good (W : Rules A M k) (v : Row A k) := chance W.law fun s => W.test s v

def phi (W : Rules A M k) (P : UE.Dist A) := (iid P k).E W.good

def common (W : Rules A M k) (a : A) := ∀ j, 0 < W.law j → W.test j (fun _ => a)

omit [Fintype A] in
theorem good_mem (W : Rules A M k) (v : Row A k) : W.good v ∈ Set.Icc (0:ℝ) 1 :=
  ⟨chance_nn ..,chance_le ..⟩

theorem phi_mem (W : Rules A M k) (P : UE.Dist A) :
    W.phi P ∈ Set.Icc (0:ℝ) 1 := (iid P k).bounds W.good_mem

variable [Nonempty A]

theorem phi_error (W : Rules A M k) (P : UE.Dist A) :
    |W.phi P - (Fintype.card A:ℝ)⁻¹| ≤ diff P (uniformLaw A) ^ k := by
  classical
  unfold phi good chance
  rw [Dist.swap,← W.law.const ((Fintype.card A:ℝ)⁻¹),← W.law.sub]
  apply W.law.abs_bound
  intro s
  have he : (iid P k).E (fun v => mask (W.test s v)) = accept (W.test s) P := by
    change (∑ v, (∏ i, P (v i)) * mask (W.test s v)) = _
    simp [mask,accept,mul_ite]
  rw [he]
  simpa only [Fintype.card_fin] using! acceptance (W.ue s) P.val P.one

theorem phi_uniform (W : Rules A M k) (hk : 0 < k) :
    W.phi (uniformLaw A) = (Fintype.card A:ℝ)⁻¹ := by
  have hh := W.phi_error (uniformLaw A)
  simpa [diff,zero_pow hk.ne',sub_eq_zero] using hh

theorem column (W : Rules A M k) (j : Fin k) (x : Row A k) :
    (uniformLaw A).E (fun a => W.good (Function.update x j a)) =
      (Fintype.card A:ℝ)⁻¹ := by
  simp only [good,chance]
  rw [Dist.swap,← W.law.const ((Fintype.card A:ℝ)⁻¹)]
  apply W.law.eq
  intro t
  obtain ⟨a,ha,hu⟩ := W.ue t j x
  rw [uniformLaw,Dist.uniform_E,Fintype.sum_eq_single a,keep ha,one_div]
  intro b hb
  exact drop fun h => hb (hu b h)

theorem one_slot (W : Rules A M k) (hk : 2 ≤ k) (j : Fin k) (f : A → ℝ) :
    (iid (uniformLaw A) k).E (fun v => W.good v * f (v j)) =
      (Fintype.card A:ℝ)⁻¹ * (uniformLaw A).E f := by
  have : Nontrivial (Fin k) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  obtain ⟨i,hi⟩ := exists_ne j
  rw [iid_refresh _ i]
  simp only [Function.update_of_ne (Ne.symm hi),Dist.right,W.column,Dist.left,iid_at]

theorem on_product (W : Rules A M k) (hk : 2 ≤ k) {r : A → ℝ} (hr : ∀ a, 0 ≤ r a) :
    (iid (uniformLaw A) k).E (fun v => W.good v * ∏ i, r (v i)) ≤
      (Fintype.card A:ℝ)⁻¹ * (uniformLaw A).E fun a => r a ^ k := by
  have hk' : 0 < k := by omega
  have he (v : Row A k) :
      W.good v * ∏ i, r (v i) ≤ (∑ i, W.good v * r (v i)^k) / k := by
    rw [← Finset.mul_sum,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (gm_bound hk' (fun i => r (v i))
      (fun i => hr _)) (W.good_mem v).1
  refine ((iid (uniformLaw A) k).mono he).trans_eq ?_
  rw [Dist.div,Dist.sum _ univ (fun v i => W.good v * r (v i)^k)]
  simp only [W.one_slot hk _ (fun a => r a^k),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

end Rules

end
end UE

