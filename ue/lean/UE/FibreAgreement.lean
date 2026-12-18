module
public import UE.FibrePairs

@[expose] public section
namespace UE.Fibre
open Real Finset Filter Topology
noncomputable section
variable {A M V : Type} [Fintype M] [Fintype A] [Fintype V] [DecidableEq V]
  [Nonempty A] {k m K : ℕ} {W : Rules A M k} {X : Sample V M m k}
  {U S T : Finset V} {i j : V} {p t ε : ℝ}
open scoped Classical
variable {B : Finset V}

theorem solution_bound (hz : 0 < found W X) {f : (V → A) → ℝ} {a : ℝ}
    (h : ∀ z, solves W X z → |f z| ≤ a) : |(solutionLaw W X).E f| ≤ a := by
  refine ((solutionLaw W X).abs_le f).trans ?_
  apply le_of_mul_le_mul_left _ hz
  rw [solution_sum,found,Finset.sum_mul]
  apply sum_le_sum
  intro z _
  by_cases hs : solves W X z
  · exact mul_le_mul_of_nonneg_left (h z hs) (mask_nn _)
  rw [drop hs,zero_mul,zero_mul]

variable [DecidableEq A]

omit [DecidableEq V] [Nonempty A] in
theorem inside_pairs (ht : 0 ≤ t) {z : V → A} (h : closeTo W (10*t) B z) :
    |(∑ i ∈ B, ∑ j ∈ B, mask (z i = z j)) - (B.card:ℝ)^2| ≤
      20*t*(Fintype.card V:ℝ)^2 := by
  have he : (∑ i ∈ B, ∑ j ∈ B, mask (z i = z j)) ≤ ∑ _i ∈ B, ∑ _j ∈ B, (1:ℝ) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => mask_le _
  rw [sum_const,nsmul_eq_mul] at he
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  rw [abs_of_nonpos (sub_nonpos.mpr (by rw [sq]; exact he)),← counts_sq]
  obtain ⟨a,_,ha⟩ := h
  have hc := single_le_sum (f:=fun a => ((group z a B).card:ℝ)^2)
    (fun _ _ => sq_nonneg _) (mem_univ a)
  have hb : (B.card:ℝ) ≤ Fintype.card V := Nat.cast_le.mpr (card_le_univ B)
  linarith only [hc,sq_nonneg ((B.card:ℝ) - (group z a B).card),
    mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) B.card),
    mul_le_mul_of_nonneg_right hb (show 0 ≤ t*Fintype.card V by positivity)]

theorem mass_inside (hz : 0 < found W X) (ht : 0 ≤ t)
    (h : ∀ z, solves W X z → closeTo W (10*t) B z) :
    |mass W X B B - (1-1/(Fintype.card A:ℝ)) * (B.card:ℝ)^2| ≤
      20*t*(Fintype.card V:ℝ)^2 := by
  have hh := solution_bound hz (f:=fun z =>
    (∑ i ∈ B, ∑ j ∈ B, mask (z i = z j)) - (B.card:ℝ)^2)
    (fun z hz' => inside_pairs ht (h z hz'))
  simp only [Dist.sub,Dist.const,Dist.sum] at hh
  unfold mass corr chance
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul]
  convert hh using 2
  ring

variable [Nonempty V]

omit [Nonempty A] [DecidableEq A] [Fintype A] in
theorem fraction_square {x : Table V m k}
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hb : |fraction x-p| ≤ t) :
    |fraction x^2 - p^2| ≤ 2*t := by
  have hf := fraction_mem x
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg hf.1 hp.1)]
  exact mul_le_mul (by linarith only [hf.2,hp.2]) hb (by positivity) (by positivity)

theorem agree (hz : 0 < found W X)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (ht : 0 ≤ t) (ht' : t ≤ 1) (hf : ∀ i ∈ U, Flexible W X i K)
    (hd : Disjoint U (backbone X.1))
    (hs : (Fintype.card V:ℝ) ≤ U.card + ((backbone X.1).card:ℝ) + t * Fintype.card V)
    (hK : (K:ℝ) ≤ t^2 * Fintype.card V)
    (hb : |fraction X.1-p| ≤ t)
    (h : ∀ z, solves W X z → closeTo W (10*t) (backbone X.1) z) :
    |equalityRate W X - 1/(Fintype.card A:ℝ) - (1-1/(Fintype.card A:ℝ))*p^2| ≤ 40*t := by
  let c := 1-1/(Fintype.card A:ℝ)
  let n := (Fintype.card V:ℝ)
  let B := backbone X.1
  have hc : |c| ≤ 1 := by
    have hu : 1/(Fintype.card A:ℝ) ≤ 1 := one_div_le_one_div_of_le
      (by norm_num : (0:ℝ) < 1) (by exact_mod_cast Fintype.card_pos (α:=A)) |>.trans (by norm_num)
    exact abs_sub_le_iff.mpr ⟨sub_le_self _ (by positivity), (sub_le_self _ zero_le_one).trans hu⟩
  have h1 := mass_reduce hz ht ht' hf hd hs hK
  have h2 := mass_inside hz ht h
  have h3 : |mass W X univ univ - c * (B.card:ℝ)^2| ≤ 24*t*n^2 :=
    (abs_sub_le _ (mass W X B B) _).trans ((add_le_add h1 h2).trans_eq (by unfold n; ring))
  have h4 : |equalityRate W X - 1/(Fintype.card A:ℝ) - c*(fraction X.1)^2| ≤ 24*t := by
    rw [agreement_identity,fraction_def,div_pow,← mul_div_assoc,← sub_div,abs_div,
      abs_of_nonneg (sq_nonneg (Fintype.card V:ℝ)),div_le_iff₀ (by positivity)]
    exact h3
  have h5 : |c*(fraction X.1)^2 - c*p^2| ≤ 2*t := by
    rw [← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (by positivity) hc).trans (fraction_square hp hb)
  exact (abs_sub_le _ (c*(fraction X.1)^2) _).trans ((add_le_add h4 h5).trans (by linarith))


/-- Deterministic canonical-set, witness and agreement estimates on one instance.
    All candidate sets and tolerances are covered at once. -/
theorem conclusions (hz : 0 < found W X) (hq : 2 ≤ Fintype.card A)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (ht : 0 ≤ t) (ht' : t ≤ 1) (hf : ∀ i ∈ U, Flexible W X i K)
    (hd : Disjoint U (backbone X.1))
    (hs : (Fintype.card V:ℝ) ≤ U.card + ((backbone X.1).card:ℝ) + t * Fintype.card V)
    (hK : (K:ℝ) ≤ t^2 * Fintype.card V)
    (hb : |fraction X.1-p| ≤ t) (hr : rigid W (p-t) t X) :
    (∀ z, solves W X z → closeTo W (10*t) (backbone X.1) z) ∧
    (∀ (ε : ℝ) (S : Finset V), (∀ z, solves W X z → closeTo W ε S z) →
      ((S \ backbone X.1).card:ℝ) ≤
        ((Fintype.card A:ℝ)/(Fintype.card A-1)*ε + 3*t)*Fintype.card V) ∧
    |equalityRate W X - 1/(Fintype.card A:ℝ) - (1-1/(Fintype.card A:ℝ))*p^2| ≤ 40*t := by
  have hc := canonical hz hq ht hf hd hs hK hb hr
  exact ⟨hc, outside hz hq ht hf hd hs hK, agree hz hp ht ht' hf hd hs hK hb hc⟩

end
end UE.Fibre
