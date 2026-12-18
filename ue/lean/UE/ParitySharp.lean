module
public import UE.ParitySlope

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {k n m l j : ℕ} {a c b p s y z ε δ : ℝ}

namespace Parity
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]


def admissible (ε : ℝ) (x : Table V m k) (S : Finset V) :=
   ∀ v, kernel x v → closeTo (checks k) ε S v

/-- Maximum over sets chosen after seeing all the rows. -/
def largest (ε : ℝ) (x : Table V m k) :=
  (univ.filter (admissible ε x)).sup Finset.card

omit [DecidableEq V] in
theorem le_largest {ε : ℝ} {x : Table V m k} {S : Finset V} (hs : admissible ε x S) :
    S.card ≤ largest ε x :=
  Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_univ _,hs⟩)

omit [DecidableEq V] in
theorem attains (ε : ℝ) (x : Table V m k) (he : 0 ≤ ε) :
    ∃ S, admissible ε x S ∧ largest ε x = S.card := by
  let T := univ.filter (admissible ε x)
  have he' : admissible ε x ∅ := by
    intro v _
    refine ⟨0,fun _ _ => ?_,?_⟩
    · change ∑ _ : Fin k, (0:Bit) = 0
      simp
    rw [card_empty,Nat.cast_zero]; positivity
  obtain ⟨S,hs,hm⟩ := T.exists_max_image Finset.card ⟨∅,mem_filter.mpr ⟨mem_univ _,he'⟩⟩
  have hh : admissible ε x S := (mem_filter.mp hs).2
  exact ⟨S,hh,le_antisymm (Finset.sup_le hm) (le_largest hh)⟩

omit [DecidableEq V] in
theorem enlarge {x : Table V m k} (h : wide p (ε/2) x) (h0 : 0 < p) (ha : a ≤ 1)
    (hp : p < a) (hp' : a-p < ε/4) (hn : 1 ≤ ε/4 * Fintype.card V) :
    a * Fintype.card V ≤ (largest ε x : ℝ) := by
  obtain ⟨S,hs,hu⟩ := h
  have he := lt_trans (sub_pos.mpr hp) hp'
  let n := Fintype.card V
  have hh : ⌈a*n⌉₊ ≤ n := Nat.ceil_le.mpr (mul_le_of_le_one_left (by positivity) ha)
  obtain ⟨T,ht,hT⟩ := exists_superset_card_eq (le_max_left S.card ⌈a*n⌉₊)
    (max_le (card_le_univ _) hh)
  have hc : a * (n:ℝ) ≤ T.card := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr (hT.symm ▸ le_max_right _ _ : ⌈a*n⌉₊ ≤ T.card))
  refine hc.trans (Nat.cast_le.mpr (le_largest ?_))
  intro v hv
  obtain ⟨b,hb,hb'⟩ := hu v hv
  have ht' : group v b S ⊆ group v b T := filter_subset_filter _ ht
  have he' := (Nat.cast_le (α := ℝ)).mpr (card_le_card ht')
  refine ⟨b,hb,?_⟩
  rw [hT,Nat.cast_max]
  refine max_le ?_ ?_
  · linarith only [hb',he',mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]
  have hl := Nat.ceil_lt_add_one (show 0 ≤ a*n from mul_nonneg (h0.trans hp).le (by positivity))
  unfold n at hl
  linarith only [hl,hb',hs,he',hn,mul_le_mul_of_nonneg_right hp'.le
    (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]

variable {M : ℕ → ℕ}

/-- Proposition 18, simultaneously for ordered distinct rows and independent
slots, including sequences approaching the density from either side. -/
theorem sharpness (hk : 3 ≤ k) (hz : 0 < z) (he : truncMean z = k)
    (hy : z < y) (hm : HasRate M (density k y)) (heps : 0 < ε) (hd : 0 < δ)
    {η : ℝ} (heta : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      Fintype.card V = n → ∀ mode,
      chance (iid (slots mode V k) (M n))
        (fun x => ¬ (survival y ≤ largest ε x/(n:ℝ) ∧
          largest ε x/(n:ℝ) ≤ survival y + 2*ε + η)) ≤ δ := by
  have hs := surv (hz.trans hy)
  have hc := density_pos (by omega : 0 < k) (hz.trans hy)
  let c := density k y + 1
  have hc' : 0 < c := by unfold c; positivity
  have he' := div_pos heps (by norm_num : (0:ℝ) < 4)
  obtain ⟨p,hp,hp'⟩ := exists_between (max_lt hs.1 (sub_lt_self (survival y) he'))
  have h0 := (le_max_left ..).trans_lt hp
  have hp'' : survival y-p < ε/4 := by linarith only [(le_max_right ..).trans_lt hp]
  obtain ⟨t,ht,hl⟩ := high_threshold (checks k) hk hz he hy h0 hp' (half_pos heps) (half_pos hd)
  filter_upwards [hl,hm.lower ht,hm.upper (by unfold c; linarith : density k y < c),
    (size_top.const_mul_atTop he').eventually (eventually_ge_atTop 1),
    large_enough k,eventually_gt_atTop 0,wide_rare hk hz he hy hm
      (lt_add_of_pos_right (survival y) heta) ε
      (mul_pos (exp_pos (-(2*c*k^2))) (half_pos hd))]
    with n hlow ht' hc'' hn hb hpos hwide
  intro V _ _ _ hv mode
  have hw : chance (law (checks k) mode V (M n))
      (fun X => wide (survival y+η+2*ε) ε X.1) ≤ δ/2 := by
    refine transfer _ _ _ hc'.le (by rwa [hv]) (by rwa [hv]) ?_
    rw [chance,game,Dist.prod_E]
    simp only [Dist.const]
    exact hwide hv
  have hm' : ∀ F : Table V (M n) k → Prop, chance (iid (slots mode V k) (M n)) F =
       chance (law (checks k) mode V (M n)) (fun X => F X.1) := by
    intro F
    simp only [chance,law,Dist.prod_E,Dist.const]
  rw [hm']
  refine (chance_mono _ ?_).trans ((chance_pair _ _ _).trans
    ((add_le_add (hlow hv ht' mode) hw).trans_eq (add_halves δ)))
  intro X hx
  by_cases h : rigid (checks k) p (ε/2) X
  · right
    have hL := enlarge (x := X.1) (p := p) (a := survival y) (ε := ε)
      h h0 hs.2.le hp' hp'' (by rwa [hv])
    rw [hv] at hL
    have hv' : (0:ℝ) < n := by positivity
    have hh := lt_of_not_ge (fun h => hx ⟨(le_div_iff₀ hv').mpr hL,h⟩)
    obtain ⟨S,hS,hE⟩ := attains ε X.1 heps.le
    refine ⟨S,?_,hS⟩
    rw [hv,← hE]
    linarith only [(lt_div_iff₀ hv').mp hh]
  exact Or.inl h

end Parity
end
end UE
