module
public import UE.FibreSize

@[expose] public section
namespace UE.Fibre
open Real Finset Filter Topology
noncomputable section
variable {A M V : Type} [Fintype M] [Fintype A] [Fintype V] [DecidableEq V]
  [Nonempty A] {k m K : ℕ} {W : Rules A M k} {X : Sample V M m k}
  {U S T : Finset V} {i j : V} {p t ε : ℝ}
open scoped Classical
variable {B : Finset V}

theorem mass_swap (W : Rules A M k) (X : Sample V M m k) (S T : Finset V) :
    mass W X S T = mass W X T S := by
  unfold mass
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => corr_symm W X i j

theorem mass_compl (W : Rules A M k) (X : Sample V M m k) (B T : Finset V) :
    mass W X B T + mass W X Bᶜ T = mass W X univ T := by
  exact sum_add_sum_compl B _

theorem mass_bound (W : Rules A M k) (X : Sample V M m k) (S T : Finset V) :
    |mass W X S T| ≤ (S.card:ℝ)*T.card := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (i : V) : |∑ j ∈ T, corr W X i j| ≤ (T.card:ℝ) :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun j _ => corr_abs W X i j)).trans
      (by simp))
  simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum (s:=S) fun i _ => h i)

theorem mass_outside (hz : 0 < found W X)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hf : ∀ i ∈ U, Flexible W X i K)
    (hd : Disjoint U B)
    (hs : (Fintype.card V:ℝ) ≤ U.card + (B.card:ℝ) + t * Fintype.card V)
    (hK : (K:ℝ) ≤ t^2 * Fintype.card V) (T : Finset V) :
    |mass W X Bᶜ T| ≤ 2*t*(Fintype.card V:ℝ)^2 := by
  have hu : U ⊆ Bᶜ := fun _ hi => mem_compl.mpr (disjoint_left.mp hd hi)
  have he : Bᶜ \ U = (U ∪ B)ᶜ := by
    ext i
    simp [and_comm]
  have hr := residual hd hs
  rw [← he] at hr
  have he' : mass W X U T + mass W X (Bᶜ \ U) T = mass W X Bᶜ T := by
    unfold mass
    rw [add_comm]
    exact sum_sdiff hu
  rw [← he']
  have ht2 := mul_le_of_le_one_right ht ht'
  have hk := hK.trans (mul_le_mul_of_nonneg_right (show t^2 ≤ t by rw [sq]; exact ht2)
    (Nat.cast_nonneg (α:=ℝ) _))
  have hsize : (T.card:ℝ) ≤ Fintype.card V := Nat.cast_le.mpr (card_le_univ _)
  have h1 := (mass_abs hz hf T).trans (mul_le_mul_of_nonneg_right hk (by positivity))
  have h2 := (mass_bound W X (Bᶜ \ U) T).trans
    (mul_le_mul hr hsize (by positivity) (by positivity))
  exact (abs_add_le ..).trans ((add_le_add h1 h2).trans_eq (by ring))

theorem mass_reduce (hz : 0 < found W X)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hf : ∀ i ∈ U, Flexible W X i K)
    (hd : Disjoint U B)
    (hs : (Fintype.card V:ℝ) ≤ U.card + (B.card:ℝ) + t * Fintype.card V)
    (hK : (K:ℝ) ≤ t^2 * Fintype.card V) :
    |mass W X univ univ - mass W X B B| ≤ 4*t*(Fintype.card V:ℝ)^2 := by
  have he : mass W X univ univ - mass W X B B = mass W X Bᶜ B + mass W X Bᶜ univ := by
    rw [← mass_compl W X B univ,mass_swap W X B univ,← mass_compl W X B B]
    ring
  rw [he]
  have hh := mass_outside hz ht ht' hf hd hs hK
  exact (abs_add_le ..).trans ((add_le_add (hh B) (hh univ)).trans_eq (by ring))

variable [Nonempty V]

omit [DecidableEq V] in
theorem iid_pair (f : V → V → ℝ) :
    (iid (uniformLaw V) 2).E (fun I => f (I 0) (I 1)) =
      (∑ i, ∑ j, f i j) / (Fintype.card V:ℝ)^2 := by
  simp only [iid_succ, Fin.cons_zero, Fin.cons_one, Dist.const]
  rw [uniformLaw, Dist.uniform_E]
  simp only [Dist.uniform_E,← Finset.sum_div,div_div,sq]

theorem agreement_identity (W : Rules A M k) (X : Sample V M m k) :
    equalityRate W X - 1/(Fintype.card A:ℝ) =
      mass W X univ univ / (Fintype.card V:ℝ)^2 := by
  rw [mass,← iid_pair (corr W X)]
  simp only [corr,chance,Dist.sub,Dist.const,equalityRate,answers,Dist.image_E,Function.comp_apply]


variable [DecidableEq A]

/-- The diagonal frequency on arbitrary finite vertex types. -/
def observed (D : Finset (V → A)) :=
  (∑ I : Fin 2 → V, ((D.filter (fun z => z (I 0) = z (I 1))).card:ℝ) / D.card) /
    (Fintype.card V:ℝ)^2

theorem observed_eq (hz : 0 < found W X) :
    observed (pool W X) = equalityRate W X := by
  have he (I : Config V 2) :
      chance (answers W X I) (fun v => v 0 = v 1) =
      (((pool W X).filter (fun z => z (I 0) = z (I 1))).card:ℝ) / (pool W X).card := by
    have hh := solution_sum W X (fun z => mask (z (I 0) = z (I 1)))
    simp_rw [← mask_and] at hh
    rw [pool_size] at hh hz
    rw [eq_div_iff hz.ne',mul_comm]
    simp only [chance,answers,Dist.image_E,Function.comp_apply]
    rw [hh,pool,filter_filter]
    simp only [mask_def,sum_boole]
  rw [equalityRate,iid_uniform,uniformLaw,Dist.uniform_E]
  simp only [he,Config,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  rfl

end
end UE.Fibre
