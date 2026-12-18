module
public import UE.Threshold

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

omit [DecidableEq A] [DecidableEq V] [Fintype A] [Nonempty A] in
theorem always_satisfies {u : A} (hu : W.common u) (mode : Sampling)
    (V : Type) [Fintype V] [Nonempty V] (m : ℕ) :
    chance (law W mode V m) (fun X => ¬solves W X (fun _ => u)) = 0 := by
  rw [chance,law,Dist.prod_E]
  calc
    _ = (iid (slots mode V k) m).E (fun _ => 0) := by
      apply Dist.eq
      intro x
      rw [← Dist.const (iid W.law m) 0]
      exact eq_on_pos _ fun s hs => drop (not_not.mpr (fun e => hu (s e) (iid_support hs e)))
    _ = 0 := Dist.const _ _

omit [DecidableEq A] [Nonempty V] [Nonempty A] in
theorem found_pos (W : Rules A M k) (X : Sample V M m k) :
    0 < found W X ↔ ∃ z, solves W X z := by
  constructor
  · intro h
    by_contra! h0
    simp [found,fun z => drop (h0 z)] at h
  · rintro ⟨z,h⟩
    exact sum_pos' (fun _ _ => mask_nn _) ⟨z,mem_univ _,by rw [keep h]; exact zero_lt_one⟩

theorem upper_mass (hk : 3 ≤ k) {y z : ℝ} (hz : 0 < z) (he : truncMean z = k)
    (hy : z < y) : 5/6 < survival y := by
  refine lt_trans ?_ (surv_inc ((root_two hk hz he).trans hy))
  rw [survival,exp_neg]
  have hi : (exp 2)⁻¹ < (7:ℝ)⁻¹ := (inv_lt_inv₀ (exp_pos _) (by norm_num)).mpr exp_seven
  linarith

omit [Nonempty A] [DecidableEq V] in
theorem large_constant (hr : rigid W (5/6) (1/24) Y) (hz : solves W Y z) :
    ∃ a : A, W.common a ∧ 3/4 ≤ agreement z (fun _ => a) := by
  obtain ⟨S,hS,hs⟩ := hr
  obtain ⟨a,ha,hh⟩ := hs z hz
  have ht : ((group z a S).card:ℝ) ≤ hist z a := by
    exact_mod_cast card_le_card (filter_subset_filter (fun i => z i = a) (subset_univ S))
  refine ⟨a,ha,?_⟩
  change 3/4 ≤ empirical z a
  rw [empirical_apply,le_div_iff₀ (by positivity)]
  linarith only [hS,hh,ht,Nat.cast_nonneg (α:=ℝ) (Fintype.card V)]

end
end UE

