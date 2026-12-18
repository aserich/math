module
public import UE.Constant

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

def equalityRate (W : Rules A M k) (X : Sample V M m k) :=
  (iid (uniformLaw V) 2).E (fun I =>
     chance (answers W X I) (fun u => u 0 = u 1))

theorem equality_rate (hr : rigid W (5/6) (1/24) Y) (hz : 0 < found W Y) :
    9/16 ≤ equalityRate W Y := by
  simp only [equalityRate,chance,answers,Dist.image_E]
  rw [Dist.swap]
  apply le_of_mul_le_mul_left _ hz
  rw [solution_sum]
  conv_lhs => rw [found,Finset.sum_mul]
  refine sum_le_sum fun z _ => ?_
  by_cases hs : solves W Y z
  · rw [keep hs,one_mul,one_mul]
    obtain ⟨a,_,ha⟩ := large_constant hr hs
    have hu : 9/16 ≤ agreement z (fun _ => a) ^ 2 := by nlinarith
    rw [← agreement_power] at hu
    refine hu.trans (Dist.mono _ fun I => mask_mono fun h => ?_)
    rw [h];rfl
  · simp only [drop hs,zero_mul,le_refl]

theorem equality_gap (hq : 2 ≤ Fintype.card A) (X : Sample V M m k) :
    equalityRate W X - 1/2 ≤ 2 * localError W X 2 := by
  let f (u : Config A 2) := mask (u 0 = u 1)
  have he : (uniformLaw (Config A 2)).E f ≤ 1/2 := by
    have hs : (Fintype.card A:ℝ)⁻¹ ≤ 1/2 := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq)
    have hl := slot_tie (0:Fin 2) 1 A
    rw [iid_uniform] at hl
    exact (chance_mono _ (G := fun u : Config A 2 => u 0 = u 1 ∧ (0:Fin 2) ≠ 1)
      (F := fun u => u 0 = u 1) (fun _ h => ⟨h,by decide⟩)).trans (hl.trans hs)
  rw [equalityRate,localError,← Dist.left,← Dist.const (iid (uniformLaw V) 2) (1/2),← Dist.sub]
  refine Dist.mono _ fun I => ?_
  have hd := diff_test (answers W X I) (uniformLaw (Config A 2)) (f := f) (fun _ => ⟨mask_nn _,mask_le _⟩)
  change (answers W X I).E f - _ ≤ _
  linarith only [he,(abs_le.mp hd).2]


theorem broken_symmetry (W : Rules A M k) (hk : 3 ≤ k)
    {z : ℝ} (hz : 0 < z) (he : truncMean z = k)
    (ha : density k z < a) (hc : ∃ c, W.common c) (hq : 2 ≤ Fintype.card A) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      Fintype.card V = n → ∀ {m : ℕ}, a*n ≤ (m:ℝ) → ∀ mode,
      chance (law W mode V m) (fun X => ¬(0 < found W X ∧
        9/16 ≤ equalityRate W X ∧ 1/32 ≤ localError W X 2)) ≤ δ := by
  obtain ⟨y,⟨hy,ha'⟩,_⟩ := upper_exists hk hz he ha
  obtain ⟨c,hc',hen⟩ := high_threshold W hk hz he hy (by norm_num)
    (upper_mass hk hz he hy) (show (0:ℝ) < 1/24 by norm_num) hδ
  obtain ⟨u,hu⟩ := hc
  filter_upwards [hen] with n hn
  intro V _ _ _ hv m hm mode
  have ht := (mul_le_mul_of_nonneg_right (hc'.trans_eq ha').le
    (Nat.cast_nonneg (α := ℝ) n)).trans hm
  let G (X : Sample V M m k) := ¬solves W X (fun _ => u)
  have heq : chance (law W mode V m) G = 0 := always_satisfies hu mode V m
  have hb := chance_pair (law W mode V m) (fun X => ¬rigid W (5/6) (1/24) X) G
  rw [heq,add_zero] at hb
  refine le_trans (chance_mono _ ?_) (hb.trans (hn hv ht mode))
  intro X hx
  by_contra! hh
  have hp := (found_pos W X).mpr ⟨_,not_not.mp hh.2⟩
  have hl := equality_rate hh.1 hp
  exact hx ⟨hp,hl,by linarith only [hl,equality_gap (W := W) hq X]⟩

end
end UE

