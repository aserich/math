module
public import UE.Local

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

theorem chance_any {X D : Type} [Fintype X] [Fintype D]
    (P : UE.Dist X) (F : D → X → Prop) :
    chance P (fun x => ∃ j, F j x) ≤ ∑ j, chance P (F j) := by
  simp only [chance,← Dist.sum P univ (fun x j => mask (F j x))]
  apply P.mono
  intro x
  by_cases h : ∃ j, F j x
  · rw [keep h]
    obtain ⟨j,hj⟩ := h
    exact (keep hj).ge.trans (single_le_sum (f := fun j => mask (F j x))
      (fun _ _ => mask_nn _) (mem_univ j))
  rw [drop h]
  exact sum_nonneg fun _ _ => mask_nn _

theorem slot_tie (i j : Fin k) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] :
    chance (iid (uniformLaw V) k) (fun u => u i = u j ∧ i ≠ j) ≤ (Fintype.card V:ℝ)⁻¹ := by
  by_cases h : i = j
  · simp [chance,h,mask]
  rw [chance,iid_refresh _ i]
  simp only [Function.update_self,Function.update_of_ne (Ne.symm h),h,ne_eq,not_false_eq_true,
    and_true]
  have hh (u : V) : (uniformLaw V).E (fun v => mask (v = u)) = (Fintype.card V:ℝ)⁻¹ := by
    simp [uniformLaw,Dist.E,mask_def,mul_ite]
    rfl
  simp only [hh,Dist.const,le_refl]

def distinctChance (V : Type) [Fintype V] [Nonempty V] (k : ℕ) :=
  chance (iid (uniformLaw V) k) Function.Injective

theorem distinct_lower (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (k : ℕ) :
    1 - (k:ℝ)^2 / Fintype.card V ≤ distinctChance V k := by
  let P := iid (uniformLaw V) k
  let F (i j : Fin k) (u : Row V k) := u i = u j ∧ i ≠ j
  have hh : chance P (fun u => ¬Function.Injective u) ≤
      ∑ _i : Fin k, ∑ _j : Fin k, (Fintype.card V:ℝ)⁻¹ := by
    simp only [Function.not_injective_iff]
    refine (chance_any P (fun i u => ∃ j, F i j u)).trans (sum_le_sum fun i _ =>
      (chance_any P (F i)).trans (sum_le_sum fun j _ => slot_tie i j V))
  rw [chance_not] at hh
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  unfold distinctChance
  change _ ≤ chance P Function.Injective
  simp only [div_eq_mul_inv]
  linarith only [hh]

theorem exp_left {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 1/2) : exp (-(2*x)) ≤ 1-x := by
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have he := mul_le_mul_of_nonneg_right (add_one_le_exp (2*x)) (show 0 ≤ 1-x by linarith)
  nlinarith only [he,mul_nonneg h0 (sub_nonneg.mpr h)]

theorem distinct_many (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (hn : 2*(k:ℝ)^2 ≤ Fintype.card V) (hm : (m:ℝ) ≤ a*Fintype.card V) :
    exp (-(2*a*k^2)) ≤ distinctChance V k ^ m := by
  let u := (k:ℝ)^2/Fintype.card V
  have hh : u ≤ 1/2 := by unfold u; rw [div_le_iff₀ (by positivity)]; linarith
  have hs : m*u ≤ a*k^2 := by
    unfold u
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg (k:ℝ))]
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le
    ((exp_left (by unfold u; positivity) hh).trans (distinct_lower V k)) m)
  rw [← exp_nat_mul,exp_le_exp]
  linarith only [hs]

end
end UE

