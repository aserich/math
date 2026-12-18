module
public import UE.FibreCoverage

@[expose] public section
namespace UE.Fibre
open Real Finset Filter Topology
open scoped Classical
noncomputable section
variable {k m K n : ℕ} {p t ε δ z y : ℝ} {L : ℕ → ℕ}
  {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
variable {A M : Type} [Fintype M] [Fintype A] [Nonempty A] [DecidableEq A]
  {W : Rules A M k} {X : Sample V M m k}

/-- Canonical rigidity, uniform bounds on every proposed witness, attainment
    of the target size at fixed tolerance, and agreement under uniform solutions. -/
def Result (W : Rules A M k) (p ε : ℝ) (X : Sample V M m k) :=
  0 < found W X ∧ |fraction X.1-p| ≤ ε ∧
  (∀ z, solves W X z → closeTo W ε (backbone X.1) z) ∧
  (∀ (s : ℝ) (S : Finset V), (∀ z, solves W X z → closeTo W s S z) →
    ((S \ backbone X.1).card:ℝ) ≤
      ((Fintype.card A:ℝ)/(Fintype.card A-1)*s + ε)*Fintype.card V ∧
    (S.card:ℝ) ≤ (p+(Fintype.card A:ℝ)/(Fintype.card A-1)*s + ε)*Fintype.card V) ∧
  rigid W p ε X ∧
  |equalityRate W X - 1/(Fintype.card A:ℝ) - (1-1/(Fintype.card A:ℝ))*p^2| ≤ ε

theorem result_of_covered (hz : 0 < found W X) (hq : 2 ≤ Fintype.card A)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (ht : 0 < t) (ht' : t ≤ 1) (he : 40*t ≤ ε)
    (hn : 1 ≤ t * Fintype.card V) (hK : (K:ℝ) ≤ t^2 * Fintype.card V)
    (hb : |fraction X.1-p| ≤ t) (hs : remainder X.1 K ≤ t)
    (hr : rigid W (p-t) t X) : Result W p ε X := by
  have hf : ∀ i ∈ roots X.1 K, Flexible W X i K :=
    fun i hi => Repair.flexible W X.2 (mem_filter.mp hi).2
  have hd := disjoint X.1 K
  have hs' := remainder_small hs
  obtain ⟨hc,ho,ha⟩ := conclusions hz hq hp ht.le ht' hf hd hs' hK hb hr
  refine ⟨hz,hb.trans (by linarith),?_,?_,enlarge hp ht.le hb hn (by linarith) hc,ha.trans he⟩
  · intro v hv
    obtain ⟨a,ha',hh⟩ := hc v hv
    exact ⟨a,ha',hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (by linarith) (by positivity)))⟩
  intro s S hS
  refine ⟨(ho s S hS).trans ?_,(witness_size hz hq ht.le hf hd hs' hK hb s S hS).trans ?_⟩ <;>
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (by linarith)) (by positivity)

omit [Fintype A] [Nonempty A] [DecidableEq A] in
theorem coverage_modes (W : Rules A M k) (hk : 3 ≤ k)
    (hz : 0 < z) (he : truncMean z = k) (hy : z < y)
    (hm : HasRate L (density k y)) (hf : Coverage k L (survival y))
    (ht : 0 < t) (hd : 0 < δ) :
    ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      Fintype.card V = n → ∀ mode, chance (law W mode V (L n))
        (fun X => ¬(|fraction X.1-survival y| ≤ t ∧ remainder X.1 K ≤ t)) ≤ δ := by
  let c := density k y + 1
  have hc : 0 < c := add_pos (density_pos (by omega) (hz.trans hy)) zero_lt_one
  obtain ⟨K,hK⟩ := covered hk hz he hy hm hf ht (mul_pos (exp_pos (-(2*c*k^2))) hd)
  refine ⟨K,?_⟩
  filter_upwards [hK,large_enough k,hm.upper (show density k y < c by unfold c; linarith)]
    with n h hn hl
  intro V _ _ _ hv mode
  subst n
  apply transfer W _ mode hc.le hn hl
  rw [game,chance,Dist.prod_E]
  simp only [Dist.const]
  exact h rfl

theorem limit (W : Rules A M k) (hk : 3 ≤ k)
    (hz : 0 < z) (he : truncMean z = k) (hy : z < y)
    (hm : HasRate L (density k y)) (hc : ∃ a, W.common a) (hq : 2 ≤ Fintype.card A)
    (hf : Coverage k L (survival y)) (heps : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      Fintype.card V = n → ∀ mode,
      chance (law W mode V (L n)) (fun X => ¬Result W (survival y) ε X) ≤ δ := by
  obtain ⟨a,ha⟩ := hc
  let p := survival y
  have hp : p ∈ Set.Ioo (0:ℝ) 1 := surv (hz.trans hy)
  let t := min (p/2) (ε/40)
  have ht : 0 < t := lt_min (half_pos hp.1) (by positivity)
  have ht0 : t < p := (min_le_left ..).trans_lt (half_lt_self hp.1)
  have ht1 : t ≤ 1 := (ht0.trans hp.2).le
  have ht2 : 40*t ≤ ε := by linarith only [show t ≤ ε/40 from min_le_right ..]
  obtain ⟨K,hK⟩ := coverage_modes W hk hz he hy hm hf ht (half_pos hd)
  obtain ⟨c,hc,hr⟩ := high_threshold W hk hz he hy (sub_pos.mpr ht0) (sub_lt_self p ht)
    ht (half_pos hd)
  filter_upwards [hK,hr,hm.lower hc,(size_top.const_mul_atTop ht).eventually
    (eventually_ge_atTop 1),(size_top.const_mul_atTop (sq_pos_of_pos ht)).eventually
    (eventually_ge_atTop (K:ℝ))] with n h1 h2 hl hn hk'
  intro V _ _ _ hv mode
  let P := law W mode V (L n)
  let G (X : Sample V M (L n) k) := ¬solves W X (fun _ => a)
  have hg : chance P G = 0 := always_satisfies ha mode V (L n)
  have hu := (chance_pair P _ _).trans (add_le_add (h1 hv mode) (h2 hv hl mode))
  have hh := (chance_pair P G _).trans (add_le_add hg.le hu)
  refine (chance_mono P ?_).trans (hh.trans_eq (by rw [zero_add,add_halves]))
  intro X hx
  by_contra! h
  obtain ⟨hv',⟨hb,hs⟩,hr'⟩ := h
  have hz' := (found_pos W X).mpr ⟨fun _ => a,not_not.mp hv'⟩
  exact hx (result_of_covered hz' hq (Set.Ioo_subset_Icc_self hp) ht ht1 ht2
    (by rw [hv]; exact hn) (by rw [hv]; exact hk') hb hs hr')

end
end UE.Fibre
