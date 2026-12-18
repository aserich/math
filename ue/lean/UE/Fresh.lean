module
public import UE.Refute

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

end
end UE

