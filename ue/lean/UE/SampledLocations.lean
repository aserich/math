module
public import UE.AllModels

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {k n m l j : ℕ} {a c b p s y z ε δ : ℝ}

variable {V A M : Type} [Fintype V] [Fintype A] [Fintype M] [DecidableEq V]
    [Nonempty V] [Nonempty A] {W : Rules A M k}


def sampledTV (W : Rules A M k) (X : Sample V M m k) (I : Config V l) :=
  diff (answers W X I) (uniformLaw (Config A l))/2

theorem tv_range {D : Type} [Fintype D] (P Q : UE.Dist D) :
    diff P Q / 2 ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (diff_nn ..) (by norm_num),?_⟩
  have hh : diff P Q ≤ ∑ j, (P j + Q j) := by
    refine sum_le_sum fun j _ => abs_le.mpr ?_
    constructor <;> linarith only [P.nn j,Q.nn j]
  rw [sum_add_distrib,P.one,Q.one] at hh
  linarith

theorem local_range (W : Rules A M k) (X : Sample V M m k) (l : ℕ) :
    localError W X l ∈ Set.Icc (0:ℝ) 1 :=
  Dist.bounds _ fun _ => tv_range .. 

/-- Include the randomness of the sampled locations, conditional on a
satisfiable instance. The joint probability is not divided by P[Z>0]. -/
theorem location_markov (W : Rules A M k) (R : UE.Dist (Sample V M m k)) (l : ℕ)
    (ht : 0 < ε) (ha : 0 ≤ a) :
    chance (R.prod (iid (uniformLaw V) l)) (fun X =>
      0 < found W X.1 ∧ ε < sampledTV W X.1 X.2) ≤
      chance R (fun X => 0 < found W X ∧ a < localError W X l) + a/ε := by
  rw [chance,Dist.prod_E,chance,← R.const (a/ε),← R.add]
  apply R.mono
  intro X
  by_cases hx : 0 < found W X
  · simp only [hx,true_and]
    by_cases h : a < localError W X l
    · rw [keep h]
      exact (chance_le _ _).trans (le_add_of_nonneg_right (div_nonneg ha ht.le))
    rw [drop h,zero_add]
    refine (markov _ (f := sampledTV W X) (fun _ => (tv_range ..).1) ht
      (fun _ hs => hs.le)).trans ?_
    exact div_le_div_of_nonneg_right (le_of_not_gt h) ht.le
  simp only [hx,false_and,drop (not_false),Dist.const,zero_add]
  exact div_nonneg ha ht.le

variable [DecidableEq A]

theorem location_limit (W : Rules A M k) (hk : 3 ≤ k)
    (hz : 0 < z) (he : truncMean z = k) (h0 : 0 ≤ a) (ha : a < density k z)
    (l : ℕ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      Fintype.card V = n → ∀ {m : ℕ}, (m:ℝ) ≤ a*n → ∀ mode,
      chance ((law W mode V m).prod (iid (uniformLaw V) l)) (fun X =>
        0 < found W X.1 ∧ ε < sampledTV W X.1 X.2) ≤ δ := by
  have ht := mul_pos (half_pos hδ) hε
  filter_upwards [low_threshold W hk hz he h0 ha l ht (half_pos hδ)] with n hn
  intro V _ _ _ hv m hm mode
  refine (location_markov _ _ _ hε ht.le).trans ?_
  rw [mul_div_cancel_right₀ _ hε.ne']
  exact (add_le_add ((chance_mono _ fun _ h h' => h.2.not_ge h'.2.2).trans
    (hn hv hm mode)) le_rfl).trans_eq (add_halves δ)

/-- Uniform integrability here is elementary: total variation never exceeds one. -/
theorem mean_tv (W : Rules A M k) (hk : 3 ≤ k) (hz : 0 < z) (he : truncMean z = k)
    (h0 : 0 ≤ a) (ha : a < density k z) (l : ℕ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      Fintype.card V = n → ∀ {m : ℕ}, (m:ℝ) ≤ a*n → ∀ mode,
      (law W mode V m).E (fun X => localError W X l) ≤ δ := by
  filter_upwards [low_threshold W hk hz he h0 ha l (half_pos hδ) (half_pos hδ)] with n hn
  intro V _ _ _ hv m hm mode
  let R := law W mode V m
  have hh (X : Sample V M m k) :
      localError W X l ≤ mask (¬successful W X l (δ/2)) + δ/2 := by
    by_cases h : successful W X l (δ/2)
    · rw [drop (not_not.mpr h),zero_add]; exact h.2.2
    rw [keep h]
    exact (local_range W X l).2.trans (le_add_of_nonneg_right (half_pos hδ).le)
  refine (R.mono hh).trans ?_
  rw [R.add,R.const]
  exact (add_le_add (hn hv hm mode) le_rfl).trans_eq (add_halves δ)

/-- The unconditional letter probabilities in Gao--Morrison 1.21(a).
On the vanishing event of no solution we use the fallback distribution
of solutionLaw. This estimate holds uniformly over every requested word. -/
theorem averaged_words (W : Rules A M k) (hk : 3 ≤ k) (hz : 0 < z) (he : truncMean z = k)
    (h0 : 0 ≤ a) (ha : a < density k z) (l : ℕ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      Fintype.card V = n → ∀ {m : ℕ}, (m:ℝ) ≤ a*n → ∀ mode, ∀ u : Config A l,
      |(law W mode V m).E (fun X => (iid (uniformLaw V) l).E (fun I => answers W X I u))
         - ((Fintype.card A:ℝ)^l)⁻¹| ≤ δ := by
  filter_upwards [mean_tv W hk hz he h0 ha l (half_pos hδ)] with n hn
  intro V _ _ _ hv m hm mode u
  let R := law W mode V m
  let S := iid (uniformLaw V) l
  let U := uniformLaw (Config A l)
  have heq : U u = ((Fintype.card A:ℝ)^l)⁻¹ := by
    change (Fintype.card (Fin l → A):ℝ)⁻¹ = _
    rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  rw [← heq,← R.const (U u),← R.sub]
  refine (R.abs_le _).trans ?_
  have hi (X : Sample V M m k) :
      |S.E (fun I => answers W X I u) - U u| ≤ 2*localError W X l := by
    rw [← S.const (U u),← S.sub]
    refine (S.abs_le _).trans ?_
    unfold localError
    rw [← Dist.left]
    refine S.mono fun I => ?_
    exact (diff_le (answers W X I) U u).trans_eq (by ring)
  refine (R.mono hi).trans ?_
  rw [R.left]
  linarith only [show R.E (fun X => localError W X l) ≤ δ/2 from hn hv hm mode]

end
end UE
