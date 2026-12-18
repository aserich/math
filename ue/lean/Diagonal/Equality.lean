module
public import Diagonal.Gap

@[expose] public section
namespace UE.Diagonal
open Real Finset Filter Topology
noncomputable section
variable {A M V : Type} [Fintype A] [Fintype M] [Fintype V] {k n m l j : ℕ}
variable {a p t δ : ℝ} {W : Rules A M k} [Nonempty V] [DecidableEq V]
  [DecidableEq A] [Nonempty A] {Y : Sample V M m k}

omit [Nonempty A] [DecidableEq V] in
theorem majority (hr : rigid W p t Y) (hp : 5/6 ≤ p-t) {z : V → A} (hz : solves W Y z) :
    ∃ c : A, 5/6 ≤ empirical z c := by
  obtain ⟨S,hS,hs⟩ := hr
  obtain ⟨c,_,hh⟩ := hs z hz
  have ht : ((group z c S).card:ℝ) ≤ hist z c := by
    exact_mod_cast card_le_card (filter_subset_filter (fun i => z i = c) (subset_univ S))
  refine ⟨c,?_⟩
  rw [empirical_apply,le_div_iff₀ (by positivity)]
  linarith only [hS,hh,ht,mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))]

theorem diagonal_mass (hr : rigid W p t Y) (hp : 5/6 ≤ p-t)
    (hq : 2 ≤ Fintype.card A) (hz : 0 < found W Y) :
    (Fintype.card A:ℝ)⁻¹ + 2/9 ≤ equalityRate W Y := by
  simp only [equalityRate,chance,answers,Dist.image_E]
  rw [Dist.swap]
  apply le_of_mul_le_mul_left _ hz
  rw [solution_sum]
  conv_lhs => rw [found,Finset.sum_mul]
  refine sum_le_sum fun z _ => ?_
  by_cases hs : solves W Y z
  · rw [keep hs,one_mul,one_mul]
    obtain ⟨a,ha⟩ := majority hr hp hs
    exact (heavy _ a hq ha).trans_eq (read z).symm
  · simp only [drop hs,zero_mul,le_refl]

theorem diagonal_gap (W : Rules A M k) (X : Sample V M m k) :
    equalityRate W X - (Fintype.card A:ℝ)⁻¹ ≤ localError W X 2 := by
  let E (u : Config A 2) := u 0 = u 1
  have he : chance (uniformLaw (Config A 2)) E ≤ (Fintype.card A:ℝ)⁻¹ := by
    have hl := slot_tie (0:Fin 2) 1 A
    rw [iid_uniform] at hl
    exact (chance_mono _ (G := fun u : Config A 2 => u 0 = u 1 ∧ (0:Fin 2) ≠ 1)
      (F := E) (fun _ h => ⟨h,by decide⟩)).trans hl
  rw [equalityRate,localError,← Dist.const (iid (uniformLaw V) 2) ((Fintype.card A:ℝ)⁻¹),
    ← Dist.sub]
  refine Dist.mono _ fun I => ?_
  exact (sub_le_sub_left he _).trans (event_gap _ _ E)

theorem separation (W : Rules A M k) (hk : 3 ≤ k)
    {z : ℝ} (hz : 0 < z) (he : truncMean z = k)
    (ha : density k z < a) (hc : ∃ c, W.common c) (hq : 2 ≤ Fintype.card A) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      Fintype.card V = n → ∀ {m : ℕ}, a*n ≤ (m:ℝ) → ∀ mode,
      chance (law W mode V m) (fun X => ¬(0 < found W X ∧
        (Fintype.card A:ℝ)⁻¹ + 2/9 ≤ equalityRate W X ∧ 2/9 ≤ localError W X 2)) ≤ δ := by
  obtain ⟨y,⟨hy,ha'⟩,_⟩ := upper_exists hk hz he ha
  obtain ⟨p,hp,hp'⟩ := exists_between (upper_mass hk hz he hy)
  obtain ⟨c,hc',hen⟩ := high_threshold W hk hz he hy (by linarith only [hp]) hp'
    (sub_pos.mpr hp) hδ
  obtain ⟨u,hu⟩ := hc
  filter_upwards [hen] with n hn
  intro V _ _ _ hv m hm mode
  have ht := (mul_le_mul_of_nonneg_right (hc'.trans_eq ha').le
    (Nat.cast_nonneg (α := ℝ) n)).trans hm
  let G (X : Sample V M m k) := ¬solves W X (fun _ => u)
  have heq : chance (law W mode V m) G = 0 := always_satisfies hu mode V m
  have hb := chance_pair (law W mode V m) (fun X => ¬rigid W p (p-5/6) X) G
  rw [heq,add_zero] at hb
  refine le_trans (chance_mono _ ?_) (hb.trans (hn hv ht mode))
  intro X hx
  by_contra! hh
  have hf := (found_pos W X).mpr ⟨_,not_not.mp hh.2⟩
  have hl := diagonal_mass hh.1 (by linarith only) hq hf
  exact hx ⟨hf,hl,by linarith only [hl,diagonal_gap W X]⟩

end
end UE.Diagonal
