module
public import UE.FibreVariance

@[expose] public section
namespace UE.Fibre
open Real Finset Filter Topology
noncomputable section
variable {A M V : Type} [Fintype M] [Fintype A] [Fintype V] [DecidableEq V]
  [Nonempty A] {k m K : ℕ} {W : Rules A M k} {X : Sample V M m k}
  {U S T : Finset V} {i j : V} {p t ε : ℝ}
open scoped Classical
variable [DecidableEq A] {B : Finset V}

omit [Fintype V] [Fintype A] [Nonempty A] in
theorem count_transfer (z : V → A) (a : A) (S T : Finset V) :
    ((group z a S).card:ℝ) ≤ ((group z a T).card:ℝ) + (S \ T).card := by
  have hh : group z a S ⊆ group z a T ∪ (S \ T) := by
    intro i hi
    obtain ⟨hi,ha⟩ := mem_filter.mp hi
    by_cases hj : i ∈ T
    · exact mem_union_left _ (mem_filter.mpr ⟨hj,ha⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hi,hj⟩)
  exact_mod_cast (card_le_card hh).trans (card_union_le _ _)

omit [Fintype A] [Nonempty A] in
theorem restrict_close {z : V → A} (h : closeTo W ε S z) (hu : U ⊆ S)
    : closeTo W ε U z := by
  obtain ⟨a,ha,hh⟩ := h
  have hcard : ((S \ U).card:ℝ) + U.card = S.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hu
  exact ⟨a,ha,by linarith only [hcard,hh,count_transfer z a S U]⟩

omit [DecidableEq A] [Nonempty A] in
theorem residual (hd : Disjoint U B)
    (hs : (Fintype.card V:ℝ) ≤ U.card + (B.card:ℝ) + t * Fintype.card V) :
    (((U ∪ B)ᶜ).card:ℝ) ≤ t * Fintype.card V := by
  have hh := card_le_univ (U ∪ B)
  rw [card_compl,Nat.cast_sub hh,card_union_of_disjoint hd,Nat.cast_add]
  linarith

omit [Fintype A] [Nonempty A] [DecidableEq A] in
theorem beyond (hd : Disjoint U B)
    (hs : (Fintype.card V:ℝ) ≤ U.card + (B.card:ℝ) + t * Fintype.card V)
    (S : Finset V) :
    ((S \ B).card:ℝ) ≤ ((S ∩ U).card:ℝ) + t * Fintype.card V := by
  have hh : S \ B ⊆ (S ∩ U) ∪ (U ∪ B)ᶜ := by
    intro i hi
    obtain ⟨hi,hb⟩ := mem_sdiff.mp hi
    by_cases hj : i ∈ U
    · exact mem_union_left _ (mem_inter.mpr ⟨hi,hj⟩)
    exact mem_union_right _ (mem_compl.mpr (by simp [hj,hb]))
  have hcard : ((S \ B).card:ℝ) ≤ ((S ∩ U).card:ℝ) + ((U ∪ B)ᶜ).card := by
    exact_mod_cast (card_le_card hh).trans (card_union_le _ _)
  exact hcard.trans (add_le_add le_rfl (residual hd hs))

theorem outside (hz : 0 < found W X) (hq : 2 ≤ Fintype.card A)
    (ht : 0 ≤ t) (hf : ∀ i ∈ U, Flexible W X i K)
    (hd : Disjoint U B)
    (hs : (Fintype.card V:ℝ) ≤ U.card + (B.card:ℝ) + t * Fintype.card V)
    (hK : (K:ℝ) ≤ t^2 * Fintype.card V)
    (ε : ℝ) (S : Finset V) (hw : ∀ z, solves W X z → closeTo W ε S z) :
    ((S \ B).card:ℝ) ≤
      ((Fintype.card A:ℝ)/(Fintype.card A-1)*ε + 3*t)*Fintype.card V := by
  let R := S ∩ U
  have hR : ∀ i ∈ R, Flexible W X i K := fun i hi => hf i (mem_inter.mp hi).2
  obtain ⟨z,hz',hh⟩ := balanced hz hR ht hK
  obtain ⟨a,_,ha⟩ := restrict_close (hw z hz') (inter_subset_left (s₁:=S) (s₂:=U))
  let q := (Fintype.card A:ℝ)
  let n := (Fintype.card V:ℝ)
  have hq' : 2 ≤ q := by unfold q; exact_mod_cast hq
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q-1 := by linarith
  have hu : (R.card:ℝ) ≤ (R.card:ℝ)/q + t*n + ε*n :=
    ha.trans (add_le_add (hh a) le_rfl)
  have hv : (R.card:ℝ) ≤ q/(q-1)*((ε+t)*n) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hq1]
    have h := mul_le_mul_of_nonneg_right hu hq0.le
    rw [add_mul,add_mul,div_mul_cancel₀ _ hq0.ne'] at h
    linarith
  have hf' : q/(q-1) ≤ 2 := (div_le_iff₀ hq1).mpr (by linarith)
  refine (beyond hd hs S).trans ?_
  change (R.card:ℝ) + t*n ≤ (q/(q-1)*ε+3*t)*n
  linarith only [hv,mul_le_mul_of_nonneg_right hf' (show 0 ≤ t*n by unfold n; positivity)]


variable [Nonempty V]

omit [DecidableEq A] [Nonempty A] [Fintype A] in
theorem card_bounds {x : Table V m k} (hb : |fraction x-p| ≤ t) :
    (p-t) * Fintype.card V ≤ ((backbone x).card:ℝ) ∧
    ((backbone x).card:ℝ) ≤ (p+t)*Fintype.card V := by
  rw [fraction_def,abs_le] at hb
  have hn : (0:ℝ) < Fintype.card V := by positivity
  exact ⟨(le_div_iff₀ hn).mp (by linarith), (div_le_iff₀ hn).mp (by linarith)⟩

theorem canonical (hz : 0 < found W X) (hq : 2 ≤ Fintype.card A)
    (ht : 0 ≤ t) (hf : ∀ i ∈ U, Flexible W X i K)
    (hd : Disjoint U (backbone X.1))
    (hs : (Fintype.card V:ℝ) ≤ U.card + ((backbone X.1).card:ℝ) + t * Fintype.card V)
    (hK : (K:ℝ) ≤ t^2 * Fintype.card V)
    (hb : |fraction X.1-p| ≤ t) (hr : rigid W (p-t) t X) :
    ∀ z, solves W X z → closeTo W (10*t) (backbone X.1) z := by
  obtain ⟨S,hS,hw⟩ := hr
  have hv := outside hz hq ht hf hd hs hK t S hw
  have hq' : 2 ≤ (Fintype.card A:ℝ) := by exact_mod_cast hq
  have hc : (Fintype.card A:ℝ)/(Fintype.card A-1) ≤ 2 :=
    (div_le_iff₀ (by linarith)).mpr (by linarith)
  have he := mul_le_mul_of_nonneg_right hc (mul_nonneg ht (Nat.cast_nonneg (α:=ℝ) (Fintype.card V)))
  have hb' := (card_bounds hb).2
  intro z hz'
  obtain ⟨a,ha,ha'⟩ := hw z hz'
  refine ⟨a,ha,?_⟩
  linarith only [hv,hS,he,hb',ha',count_transfer z a S (backbone X.1),
    mul_nonneg ht (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))]


/-- Simultaneous upper size bound for all possible witnesses. -/
theorem witness_size (hz : 0 < found W X) (hq : 2 ≤ Fintype.card A)
    (ht : 0 ≤ t) (hf : ∀ i ∈ U, Flexible W X i K)
    (hd : Disjoint U (backbone X.1))
    (hs : (Fintype.card V:ℝ) ≤ U.card + ((backbone X.1).card:ℝ) + t * Fintype.card V)
    (hK : (K:ℝ) ≤ t^2 * Fintype.card V)
    (hb : |fraction X.1-p| ≤ t)
    (ε : ℝ) (S : Finset V) (hw : ∀ z, solves W X z → closeTo W ε S z) :
    (S.card:ℝ) ≤
      (p+(Fintype.card A:ℝ)/(Fintype.card A-1)*ε + 4*t)*Fintype.card V := by
  have hh : (S.card:ℝ) ≤ ((S \ backbone X.1).card:ℝ) + (backbone X.1).card := by
    exact_mod_cast card_le_card_sdiff_add_card
  linarith only [hh,(card_bounds hb).2,outside hz hq ht hf hd hs hK ε S hw]

omit [Fintype A] [Nonempty A] in
theorem enlarge (hp : p ∈ Set.Icc (0:ℝ) 1) (ht : 0 ≤ t)
    (hb : |fraction X.1-p| ≤ t) (hn : 1 ≤ t * Fintype.card V)
    (he : 12*t ≤ ε)
    (h : ∀ z, solves W X z → closeTo W (10*t) (backbone X.1) z) :
    rigid W p ε X := by
  have hh : ⌈p * Fintype.card V⌉₊ ≤ Fintype.card V :=
    Nat.ceil_le.mpr (mul_le_of_le_one_left (by positivity) hp.2)
  obtain ⟨S,hu,hs⟩ := exists_superset_card_eq
    (le_max_left (backbone X.1).card ⌈p * Fintype.card V⌉₊)
    (max_le (card_le_univ _) hh)
  have hc : p * Fintype.card V ≤ (S.card:ℝ) := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr (hs.symm ▸ le_max_right _ _ : ⌈p * Fintype.card V⌉₊ ≤ S.card))
  refine ⟨S,hc,fun z hz' => ?_⟩
  obtain ⟨a,ha,ha'⟩ := h z hz'
  have hg : ((group z a (backbone X.1)).card:ℝ) ≤ (group z a S).card :=
    Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hu))
  have he' := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))
  have ht' := mul_nonneg ht (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))
  refine ⟨a,ha,?_⟩
  rw [hs,Nat.cast_max]
  refine max_le (by linarith only [ha',hg,he',ht']) ?_
  have hceil := Nat.ceil_lt_add_one (mul_nonneg hp.1 (Nat.cast_nonneg (α:=ℝ) (Fintype.card V)))
  linarith only [ha',hg,he',hceil,(card_bounds hb).1,hn]

end
end UE.Fibre
