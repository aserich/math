module
public import UE.Instance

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

omit [Nonempty V] [DecidableEq V] in
theorem large_color (S : Finset V) (z : V → A) (hs : p*Fintype.card V ≤ (S.card:ℝ)) :
    ∃ a : A, p/Fintype.card A * Fintype.card V ≤ ((group z a S).card:ℝ) := by
  have he : (S.card:ℝ) = ∑ a, ((group z a S).card:ℝ) := by
    exact_mod_cast (card_eq_sum_card_fiberwise (f := z) (s := S) (t := univ)
      (fun _ _ => mem_univ _))
  have hl : (∑ _ : A, p/Fintype.card A * Fintype.card V) ≤
      ∑ a, ((group z a S).card:ℝ) := by
    rw [← he,sum_const,card_univ,nsmul_eq_mul,← mul_assoc,mul_div_cancel₀ _ (by positivity)]
    exact hs
  obtain ⟨a,_,ha⟩ := exists_le_of_sum_le univ_nonempty hl
  exact ⟨a,ha⟩

theorem positive_mark (P : UE.Dist M) : ∃ i, 0 < P i := by
  by_contra! h
  have hu := sum_nonpos (s := univ) (fun i _ => h i)
  rw [P.one] at hu
  norm_num at hu

theorem mass_floor (P : UE.Dist M) : ∃ r > 0, ∀ i, 0 < P i → r ≤ P i := by
  obtain ⟨a,ha⟩ := positive_mark P
  obtain ⟨i,hi,hu⟩ := (univ.filter (fun i => 0 < P i)).exists_min_image P.val
    ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  exact ⟨P i,(mem_filter.mp hi).2,fun j hj => hu j (mem_filter.mpr ⟨mem_univ _,hj⟩)⟩

omit [DecidableEq V] [Nonempty V] in
theorem refutation_box (hk : 0 < k) (hs : p * Fintype.card V ≤ (S.card:ℝ))
    (h : ¬closeTo W t S z) :
    ∃ i : M, 0 < W.law i ∧ ∃ B : Fin k → Finset V,
      (∀ j, min (p/Fintype.card A) t * Fintype.card V ≤ ((B j).card:ℝ)) ∧
      ∀ u : Row V k, (∀ j, u j ∈ B j) → internal S u ∧ ¬W.test i (z ∘ u) := by
  obtain ⟨a,ha⟩ := large_color S z hs
  have hu : min (p/Fintype.card A) t * Fintype.card V ≤ ((group z a S).card:ℝ) :=
    (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)).trans ha
  by_cases hc : W.common a
  · obtain ⟨i,hi⟩ := positive_mark W.law
    let j : Fin k := ⟨0,hk⟩
    let T := S.filter (fun v => z v ≠ a)
    let B (l : Fin k) := if l=j then T else group z a S
    refine ⟨i,hi,B,?_,?_⟩
    · intro l
      unfold B
      split
      · have hv : ((group z a S).card:ℝ) + T.card = S.card := by
          exact_mod_cast card_filter_add_card_filter_not (s := S) (fun v => z v=a)
        have hw : ¬(S.card:ℝ) ≤ (group z a S).card + t * Fintype.card V :=
          fun he => h ⟨a,hc,he⟩
        exact (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)).trans
          (by linarith only [hv,hw])
      exact hu
    intro u hB
    constructor
    · intro l
      have hh := hB l
      unfold B at hh
      split at hh <;> exact (mem_filter.mp hh).1
    intro hy
    have he := (W.ue i).single j (z ∘ u) (fun _ => a) hy (hc i hi) (fun l hl =>
      (mem_filter.mp (show u l ∈ group z a S from by simpa [B,hl] using hB l)).2)
    have hj : u j ∈ T := by simpa [B] using hB j
    exact (mem_filter.mp hj).2 (congrFun he j)
  unfold Rules.common at hc
  push Not at hc
  obtain ⟨i,hi,hx⟩ := hc
  refine ⟨i,hi,fun _ => group z a S,fun _ => hu,fun u hB => ⟨fun j =>
    (mem_filter.mp (hB j)).1,?_⟩⟩
  rwa [show z ∘ u = fun _ => a from funext fun j => (mem_filter.mp (hB j)).2]

end
end UE

