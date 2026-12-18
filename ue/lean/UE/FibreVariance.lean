module
public import UE.Fibre
public import UE.Readout

@[expose] public section
namespace UE.Fibre
open Real Finset Filter Topology
noncomputable section
variable {A M V : Type} [Fintype M] [Fintype A] [Fintype V] [DecidableEq V]
  [Nonempty A] {k m K : ℕ} {W : Rules A M k} {X : Sample V M m k}
  {U S T : Finset V} {i j : V} {p t ε : ℝ}
open scoped Classical

def corr (W : Rules A M k) (X : Sample V M m k) (i j : V) :=
  chance (solutionLaw W X) (fun z => z i = z j) - 1/(Fintype.card A:ℝ)

def mass (W : Rules A M k) (X : Sample V M m k) (S T : Finset V) :=
  ∑ i ∈ S, ∑ j ∈ T, corr W X i j

theorem corr_symm (W : Rules A M k) (X : Sample V M m k) (i j : V) :
    corr W X i j = corr W X j i := by
  unfold corr
  rw [show (fun z : V → A => z i = z j) = (fun z => z j = z i) from
    funext fun _ => propext eq_comm]

theorem corr_abs (W : Rules A M k) (X : Sample V M m k) (i j : V) :
    |corr W X i j| ≤ 1 := by
  have hh : 1/(Fintype.card A:ℝ) ≤ 1 := one_div_le_one_div_of_le
    (by norm_num : (0:ℝ) < 1) (by exact_mod_cast Fintype.card_pos (α:=A)) |>.trans (by norm_num)
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (by positivity)).trans (chance_le _ _),
    (sub_le_self _ (chance_nn _ _)).trans hh⟩

theorem fixed_mass (W : Rules A M k) (X : Sample V M m k) (i j : V) (a b : A) :
    found W X * (solutionLaw W X).E (fun z => mask (z i = a) * mask (z j = b)) =
      ∑ z : {z : V → A // solves W X z ∧ z i = a}, mask (z.val j = b) := by
  rw [solution_sum,← sum_subtype (univ.filter (fun z : V → A => solves W X z ∧ z i = a))
    (p:=fun z => solves W X z ∧ z i = a) (by simp) (fun z => mask (z j = b)),sum_filter]
  exact sum_congr rfl fun z _ => by
    rw [← mul_assoc,← mask_and,mask_def (solves W X z ∧ z i = a),ite_mul,one_mul,zero_mul]

theorem outside_corr (hz : 0 < found W X)
    (hf : ∀ a b : A,
      ∃ e : {z : V → A // solves W X z ∧ z i = a} ≃ {z : V → A // solves W X z ∧ z i = b},
        ∀ z j, j ∉ T → (e z).val j = z.val j)
    (hj : j ∉ T) : corr W X i j = 0 := by
  let P := solutionLaw W X
  have h (a b : A) : P.E (fun z => mask (z i = a) * mask (z j = b)) =
      P.E (fun z => mask (z i = b) * mask (z j = b)) := by
    obtain ⟨e,he⟩ := hf a b
    apply mul_left_cancel₀ hz.ne'
    unfold P
    rw [fixed_mass,fixed_mass]
    exact Fintype.sum_equiv e _ _ fun z => by rw [he z j hj]
  have h' (b : A) : P.E (fun z => mask (z j = b)) =
      (Fintype.card A:ℝ) * P.E (fun z => mask (z i = b) * mask (z j = b)) := by
    have hh := sum_congr (s₁:=univ) rfl (fun a _ => h a b)
    rw [← Dist.sum P univ (fun z a => mask (z i = a) * mask (z j = b)),
      sum_const,card_univ,nsmul_eq_mul] at hh
    simpa [mask_def,ite_mul] using hh
  have hh := sum_congr (s₁:=univ) rfl (fun b _ => h' b)
  rw [← Dist.sum P univ (fun z b => mask (z j = b)),← Finset.mul_sum,
    ← Dist.sum P univ (fun z b => mask (z i = b) * mask (z j = b))] at hh
  have ht (z : V → A) : (∑ b, mask (z i = b) * mask (z j = b)) = mask (z i = z j) := by
    simp [mask_def,mul_ite]
  simp only [ht] at hh
  unfold corr chance
  rw [sub_eq_zero,eq_div_iff (by positivity),mul_comm]
  exact hh.symm.trans (by simp [mask_def])

theorem row_abs (hz : 0 < found W X) (hf : Flexible W X i K) (S : Finset V) :
    |∑ j ∈ S, corr W X i j| ≤ (K:ℝ) := by
  obtain ⟨T,hT,he⟩ := hf
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (j : V) : |corr W X i j| ≤ mask (j ∈ T) := by
    by_cases hj : j ∈ T
    · rw [keep hj]
      exact corr_abs ..
    rw [outside_corr hz he hj,abs_zero,drop hj]
  refine (sum_le_sum (s:=S) fun j _ => h j).trans ?_
  rw [show ∑ j ∈ S, mask (j ∈ T) = ((S.filter (· ∈ T)).card:ℝ) by simp [mask_def,filter_mem_eq_inter]]
  exact Nat.cast_le.mpr ((card_le_card (fun i hi => (mem_filter.mp hi).2)).trans hT)

theorem mass_abs (hz : 0 < found W X) (hf : ∀ i ∈ U, Flexible W X i K) (S : Finset V) :
    |mass W X U S| ≤ (K:ℝ)*Fintype.card V := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i hi => row_abs hz (hf i hi) S)).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_univ U)) (by positivity)

variable [DecidableEq A]

omit [Fintype V] [DecidableEq V] [Nonempty A] [Fintype A] in
theorem counts (z : V → A) (S : Finset V) (a : A) :
    ((group z a S).card:ℝ) = ∑ i ∈ S, mask (z i = a) := by simp [group,mask_def]

omit [Fintype V] [DecidableEq V] [Nonempty A] in
theorem counts_sq (z : V → A) (S : Finset V) :
    ∑ a, ((group z a S).card:ℝ)^2 = ∑ i ∈ S, ∑ j ∈ S, mask (z i = z j) := by
  simp only [counts,sq,sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by simp [mask_def,mul_ite]

omit [Fintype V] [DecidableEq V] in
theorem centered (z : V → A) (S : Finset V) :
    ∑ a, ((group z a S).card - (S.card:ℝ)/Fintype.card A)^2 =
      ∑ i ∈ S, ∑ j ∈ S, (mask (z i = z j) - 1/(Fintype.card A:ℝ)) := by
  have hh : ∑ a, ((group z a S).card:ℝ) = S.card := by
    simp only [counts]
    rw [sum_comm]
    simp [mask_def]
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    ← Finset.sum_mul,← Finset.mul_sum,hh,counts_sq]
  field_simp
  ring


/-- Conditional fluctuation of all letter counts, including the diagonal pairs. -/
theorem variance (hz : 0 < found W X) (hf : ∀ i ∈ U, Flexible W X i K) :
    (solutionLaw W X).E (fun z =>
      ∑ a, ((group z a U).card - (U.card:ℝ)/Fintype.card A)^2) ≤ (K:ℝ)*Fintype.card V := by
  simp only [centered,Dist.sum,Dist.sub,Dist.const]
  exact (le_abs_self (mass W X U U)).trans (mass_abs hz hf U)

omit [DecidableEq A] in
theorem some_solution (hz : 0 < found W X) {f : (V → A) → ℝ} {a : ℝ}
    (h : (solutionLaw W X).E f ≤ a) : ∃ z, solves W X z ∧ f z ≤ a := by
  by_contra! h'
  have hu := mul_le_mul_of_nonneg_left h hz.le
  rw [solution_sum] at hu
  obtain ⟨y,hy⟩ := (found_pos W X).mp hz
  apply not_lt_of_ge hu
  rw [found,Finset.sum_mul]
  apply sum_lt_sum
  · intro z _
    by_cases hs : solves W X z
    · exact mul_le_mul_of_nonneg_left (h' z hs).le (mask_nn _)
    rw [drop hs,zero_mul,zero_mul]
  exact ⟨y,mem_univ _,mul_lt_mul_of_pos_left (h' y hy) (by rw [keep hy]; norm_num)⟩

theorem balanced (hz : 0 < found W X) (hf : ∀ i ∈ U, Flexible W X i K)
    (ht : 0 ≤ t) (hK : (K:ℝ) ≤ t^2 * Fintype.card V) :
    ∃ z, solves W X z ∧ ∀ a, ((group z a U).card:ℝ) ≤
      (U.card:ℝ)/Fintype.card A + t * Fintype.card V := by
  obtain ⟨z,hz',hh⟩ := some_solution hz (variance hz hf)
  refine ⟨z,hz',fun a => ?_⟩
  have hc := (single_le_sum (f:=fun a =>
    ((group z a U).card - (U.card:ℝ)/Fintype.card A)^2) (fun _ _ => sq_nonneg _) (mem_univ a)).trans hh
  have hd := hc.trans (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg (α:=ℝ) (Fintype.card V)))
  rw [mul_assoc,← sq,← mul_pow] at hd
  exact sub_le_iff_le_add'.mp (le_of_sq_le_sq hd (by positivity))

end
end UE.Fibre
