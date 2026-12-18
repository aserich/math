module
public import UE.PartialModel

@[expose] public section
namespace UE.Partial
open Real Finset Filter Topology
noncomputable section
variable {A M V : Type} [Fintype A] [Fintype M] [Fintype V] {k n m l j : ℕ}
  {a b c t r p s ε δ : ℝ} {P Q : UE.Dist A} {f g : A → ℝ}
variable {W : Rules A M k}
variable [DecidableEq A] [Nonempty V] {z : V → A}
variable [DecidableEq V] [Nonempty A]
variable {S : Finset V} {x : Table V m k}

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
    have he := W.unique i j (z ∘ u) (fun _ => a) hy (hc i hi) (fun l hl =>
      (mem_filter.mp (show u l ∈ group z a S from by simpa [B,hl] using hB l)).2)
    have hj : u j ∈ T := by simpa [B] using hB j
    exact (mem_filter.mp hj).2 (congrFun he j)
  unfold Rules.common at hc
  push Not at hc
  obtain ⟨i,hi,hx⟩ := hc
  refine ⟨i,hi,fun _ => group z a S,fun _ => hu,fun u hB => ⟨fun j =>
    (mem_filter.mp (hB j)).1,?_⟩⟩
  rwa [show z ∘ u = fun _ => a from funext fun j => (mem_filter.mp (hB j)).2]

def survivalProb (W : Rules A M k) (S : Finset V) (z : V → A) :=
  (iid (uniformLaw V) k).E (fun u =>
    chance W.law (fun i => internal S u → W.test i (z ∘ u)))

omit [DecidableEq V] [DecidableEq A] [Fintype A] [Nonempty A] in
theorem within_prob (W : Rules A M k) (S : Finset V) (z : V → A) (m) :
    chance (game W V m) (fun X => within W S X z) = survivalProb W S z ^ m := by
  rw [game,chance,Dist.prod_E]
  unfold within
  simp_rw [mask_all]
  have he (x : Table V m k) : (iid W.law m).E
      (fun y => ∏ i, mask (internal S (x i) → W.test (y i) (z ∘ x i))) =
      ∏ i, chance W.law (fun a => internal S (x i) → W.test a (z ∘ x i)) :=
    iid_product W.law m (fun i a => mask (internal S (x i) → W.test a (z ∘ x i)))
  simp_rw [he]
  exact iid_mult _ (fun u => chance W.law (fun i => internal S u → W.test i (z ∘ u))) _

omit [DecidableEq V] [DecidableEq A] [Fintype A] [Nonempty A] in
theorem pass_mem (W : Rules A M k) (S : Finset V) (z : V → A) :
    survivalProb W S z ∈ Set.Icc (0:ℝ) 1 :=
  Dist.bounds _ fun _ => ⟨chance_nn ..,chance_le ..⟩

omit [DecidableEq A] [Fintype A] [Nonempty A] in
theorem pass_box {i : M} {B : Fin k → Finset V} (ha : 0 ≤ a)
    (hB : ∀ j, a*Fintype.card V ≤ ((B j).card:ℝ))
    (hf : ∀ u : Row V k, (∀ j, u j ∈ B j) → internal S u ∧ ¬W.test i (z ∘ u)) :
    survivalProb W S z ≤ 1 - W.law i * a^k := by
  let G (u : Row V k) (s) := internal S u → W.test s (z ∘ u)
  have he (u) : chance W.law (G u) ≤ 1 - W.law i * ∏ j, token (u j) (B j) := by
    by_cases h : ∀ j, u j ∈ B j
    · have hnot : ¬G u i := fun h' => (hf u h).2 (h' (hf u h).1)
      have hd : W.law i ≤ chance W.law (fun s => ¬G u s) :=
        le_trans (le_of_eq (by rw [keep hnot,mul_one]))
          (single_le_sum (f := fun s => W.law s * mask (¬G u s))
            (fun s _ => mul_nonneg (W.law.nn _) (mask_nn _)) (mem_univ i))
      rw [chance_not] at hd
      simp only [token,h,ite_true,prod_const_one,mul_one]
      linarith
    obtain ⟨j,hj⟩ := not_forall.mp h
    rw [prod_eq_zero (mem_univ j) (by simp [token,hj]),mul_zero,sub_zero]
    exact chance_le _ _
  refine ((iid (uniformLaw V) k).mono he).trans ?_
  rw [Dist.sub,Dist.const,Dist.left,iid_product _ _ (fun j v => token v (B j))]
  refine sub_le_sub le_rfl (mul_le_mul_of_nonneg_left ?_ (W.law.nn i))
  have hl (j) : a ≤ rateIn (uniformLaw V) (B j) := by
    rw [uniformLaw,mass_unif,le_div_iff₀ (by positivity)]
    exact hB j
  simpa only [prod_const,card_univ,Fintype.card_fin] using!
    prod_le_prod₀ (s := univ) (fun _ _ => ha) (fun j _ => hl j)

def FailsTest (W : Rules A M k) (p t a : ℝ) :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
    ∀ (S : Finset V) (z : V → A), p*Fintype.card V ≤ (S.card:ℝ) →
       ¬closeTo W t S z → ∀ l, chance (game W V l) (fun X => within W S X z) ≤ exp (-(a*l))

theorem fresh (W : Rules A M k) (hk : 0 < k) (hp : 0 < p) (ht : 0 < t) :
    ∃ a > 0, FailsTest W p t a := by
  obtain ⟨r,hr,hf⟩ := mass_floor W.law
  let b := min (p/Fintype.card A) t
  have hb : 0 < b := lt_min (by positivity) ht
  let a := r*b^k
  refine ⟨a,by unfold a; positivity,?_⟩
  intro V _ _ _ S z hs hz l
  obtain ⟨i,hi,B,hB,h⟩ := refutation_box hk hs hz
  have hl : survivalProb W S z ≤ exp (-a) :=
    (pass_box hb.le hB h).trans (by
      unfold a
      linarith only [mul_le_mul_of_nonneg_right (hf i hi) (pow_nonneg hb.le k),
        add_one_le_exp (-(r*b^k))])
  rw [within_prob,show -(a*l) = l*(-a) by ring,exp_nat_mul]
  exact pow_le_pow_left₀ (pass_mem ..).1 hl _

def escapes (W : Rules A M k) (t : ℝ) (S : Finset V)
    (X : Sample V M m k) (Y : Sample V M l k) (z : V → A) :=
  within W S X z ∧ ¬closeTo W t S z ∧ within W S Y z

omit [Nonempty V] in
theorem fails_prefix (W : Rules A M k) (X : Sample V M m k) (Y : Sample V M l k)
    (hs : p*Fintype.card V ≤ (S.card:ℝ)) :
    mask (¬rigid W p t (join X Y)) * exp (baseline A (Fintype.card V) S.card) ≤
      ∑ z, mask (escapes W t S X Y z) := by
  by_cases h : rigid W p t (join X Y)
  · rw [drop (not_not.mpr h),zero_mul]
    exact sum_nonneg fun _ _ => mask_nn _
  rw [keep h,one_mul]
  have hn : ¬∀ z, solves W (join X Y) z → closeTo W t S z := fun hu => h ⟨S,hs,hu⟩
  push Not at hn
  obtain ⟨z,hz,hf⟩ := hn
  have hv := solve_join (S := S) X Y z hz
  exact extensions S z _ fun w hw =>
    ⟨within_eq hw X hv.1,fun h => hf (close_eq (fun i hi => (hw i hi).symm) h),
      within_eq hw Y hv.2⟩

def localCount (W : Rules A M k) (S : Finset V) (X : Sample V M m k) :=
  ∑ z : V → A, mask (within W S X z)

theorem fails_estimate (h : FailsTest W p t a) (hs : p*Fintype.card V ≤ (S.card:ℝ))
    (X : Sample V M m k) (l : ℕ) :
    chance (game W V l) (fun Y => ¬rigid W p t (join X Y)) ≤
      localCount W S X * exp (-(a*l)-baseline A (Fintype.card V) S.card) := by
  have hh (z : V → A) :
      chance (game W V l) (fun Y => escapes W t S X Y z) ≤
        mask (within W S X z)*exp (-(a*l)) := by
    simp only [chance,escapes,mask_and,Dist.left]
    refine mul_le_mul_of_nonneg_left ?_ (mask_nn _)
    by_cases hz : closeTo W t S z
    · rw [drop (not_not.mpr hz),zero_mul]
      exact (exp_pos _).le
    rw [keep hz,one_mul]
    exact h S z hs hz l
  unfold localCount
  rw [exp_sub,← mul_div_assoc,le_div_iff₀ (exp_pos _),chance,← Dist.right]
  refine ((game W V l).mono (fun Y => fails_prefix W X Y hs)).trans ?_
  rw [Dist.sum _ univ (fun Y z => mask (escapes W t S X Y z)),Finset.sum_mul]
  exact sum_le_sum fun z _ => hh z

end
end UE.Partial
