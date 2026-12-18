module
public import OnePool.Vacancies

@[expose] public section
open Real Selection Sockets Finset Filter Topology MeasureTheory
noncomputable section
namespace Codes.Pinning

variable {X I Z : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] [Fintype Z]
variable {n N : ℕ} [NeZero n] {a b C δ ε D : ℝ} {S : Finset X} {s : I → X}
  {p : Selection.Dist (Config Bool n)} {L : Matching X → Rate (Config Bool n)}
  {owner : X → Fin n} {J : Rate (Z × (I → Bool))}

/-- Actual gain at specified distinct vacant slots, in nats. The base
channel can depend arbitrarily on the matching off the vacant set. -/
def specified (p : Selection.Dist (Config Bool n))
    (L : Matching X → Rate (Config Bool n)) (owner : X → Fin n) (s : I → X)
    (N : ℕ) (g : Selection.Dist (I → Bool) → ℝ) :=
  (shuffle (fun _ : X => ())).E fun e => av (scattered p (L e) N) fun q =>
    g (q.image fun z => z ∘ (owner ∘ e.val ∘ s))

/-- The comparison gain draws independent positions, reveals their
posterior marginals and uses a product law for the bits. -/
def resampled (p : Selection.Dist (Config Bool n))
    (L : Matching X → Rate (Config Bool n)) (owner : X → Fin n)
    (h : S.Nonempty) (N : ℕ) (g : Selection.Dist (I → Bool) → ℝ) :=
  (shuffle (fun _ : X => ())).E fun e =>
    (joint fun _ : I => slotLaw h).E fun w => av (scattered p (L e) N) fun q =>
      g (joint (marg q ∘ owner ∘ e.val ∘ w))

variable [NeZero N] {η c : ℝ}

theorem estimate (p : Selection.Dist (Config Bool n))
    (h : S.Nonempty) (hin : ∀ i, s i ∈ S) (hs : Function.Injective s)
    (hL : ∀ e, Chan (L e) b)
    (hbase : ∀ e f : Matching X, (∀ z ∉ S, e.val z = f.val z) → L e = L f)
    (hb : ∀ e : Matching X, ∀ i,
      ((S.filter fun x => owner (e.val x) = i).card:ℝ) ≤ D)
    (hD : 0 ≤ D) (hV : δ * n ≤ (S.card:ℝ)) (hδ : 0 < δ)
    (g : Selection.Dist (I → Bool) → ℝ) (hg : Continuous g)
    (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hu : ∀ q, |g q| ≤ C) (hv : ∀ q q', |g q - g q'| ≤ η + c * diff q q') :
    |specified p L owner s N g - resampled p L owner h N g| ≤
      2*C * (Fintype.card I * (Fintype.card I * (S.card:ℝ)⁻¹)) +
        (η + c * ((D/δ)^Fintype.card I * factorError Bool (Fintype.card I) (pinError N))) := by
  let G (e : Matching X) (v : I → X) := av (scattered p (L e) N) fun q =>
    g (q.image fun z => z ∘ (owner ∘ v))
  have hG (e v) : |G e v| ≤ C :=
    Sockets.av_bound _ (hg.comp (Selection.Dist.image_ct _)) fun _ => hu _
  have hx (e σ : Matching X) (he : ∀ z, z ∉ S → σ.val z = z) (v) : G (e*σ) v = G e v := by
    have hh := hbase (e*σ) e fun z hz => by
      change e.val (σ.val z) = e.val z
      rw [he z hz]
    unfold G; rw [hh]
  have hw := independent_positions (u:=fun _ => slotLaw h) (P:=fun z => z ∈ S)
    (a:=(S.card:ℝ)⁻¹) hs hin (fun _ x he =>
      ⟨by by_contra ht; exact he (ite_eq_right ht),rfl⟩) (by positivity)
    (fun _ x => by change (if x ∈ S then _ else _) ≤ _; split <;> first | exact le_rfl | positivity)
    hC G hG hx
  refine (abs_sub_le _ _ _).trans (add_le_add hw ?_)
  rw [resampled,← Selection.Dist.sub]
  apply Selection.Dist.abs_bound
  intro e
  have he := bounded_factor ((hL e).independent_grid p N)
    (U:=fun _ : I => (slotLaw h).image (owner ∘ e.val)) (div_nonneg hD hδ.le)
    (fun _ => multiplicity h hV hδ (hb e))
  rw [← joint_transform_E (fun _ => slotLaw h) (fun _ => owner ∘ e.val)] at he
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left he hc))
  apply E_error
  intro v
  apply av_error _ (hg.comp (Selection.Dist.image_ct _))
    (hg.comp (joint_ct.comp (continuous_pi fun i => marg_ct _))) (indexGap_ct _)
  exact fun q => hv _ _


/-- Lemma 2 with arbitrary (also continuous-output) observations on
the matched variables and on an independent finite collection of new
bits Z. The two lower cutoffs are independent. In particular there is
no lower bound on the ratio of pins to bits. -/
theorem one_matching (I Z : Type) [Fintype I] [DecidableEq I] [Fintype Z]
    (hD : 0 ≤ D) (hδ : 0 < δ) (ha : 1 ≤ a) (he : 0 < ε) :
    ∃ B : ℕ, ∀ {n N : ℕ} [NeZero n] [NeZero N], B ≤ n → B ≤ N →
      ∀ {X : Type} [Fintype X] [DecidableEq X] {S : Finset X} (h : S.Nonempty)
        (owner : X → Fin n) (s : I → X), (∀ i, s i ∈ S) → Function.Injective s →
      ∀ (L : Matching X → Rate (Config Bool n)) {b : ℝ}, (∀ e, Chan (L e) b) →
      (∀ e f : Matching X, (∀ z ∉ S, e.val z = f.val z) → L e = L f) →
      (∀ e : Matching X, ∀ i, ((S.filter fun x => owner (e.val x) = i).card:ℝ) ≤ D) →
      δ * n ≤ (S.card:ℝ) → ∀ (p : Selection.Dist (Config Bool n))
      (r : Selection.Dist Z) (J : Rate (Z × (I → Bool))), Chan J a →
      let g := fun q => gain J (r.prod q)
      |specified p L owner s N g - resampled p L owner h N g| ≤ ε := by
  obtain ⟨C,c,hC,hc,hg⟩ := uniform_gain (I:=I) (Z:=Z) ha (show 0 < ε/3 by positivity)
  let l := Fintype.card I
  have hn : Tendsto (fun n : ℕ => 2*C * (l*(l*(δ*(n:ℝ))⁻¹))) atTop (𝓝 0) := by
    have hu := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hδ
    simpa only [mul_zero] using! (((hu.inv_tendsto_atTop.const_mul (l:ℝ)).const_mul
      (l:ℝ)).const_mul (2*C))
  have hm : Tendsto (fun N => c*((D/δ)^l * factorError Bool l (pinError N))) atTop
      (𝓝 0) := by
    simpa only [mul_zero] using! ((((pinError_small.const_mul (l:ℝ)).const_mul
      (Fintype.card (Config Bool l):ℝ)).const_mul ((D/δ)^l)).const_mul c)
  obtain ⟨B,hB⟩ := eventually_atTop.1
    ((hn.eventually_lt_const (show 0 < ε/3 by positivity)).and
      (hm.eventually_lt_const (show 0 < ε/3 by positivity)))
  refine ⟨B,?_⟩
  intro n N _ _ ha hb X _ _ S h owner s hi hs L b hL hr hM hV p r J hJ g
  obtain ⟨hu,hv⟩ := hg hJ r
  have ht : Continuous g := hJ.gain_ct.comp
    (Selection.Dist.prod_ct continuous_const continuous_id)
  refine (estimate (N:=N) p h hi hs hL hr hM hD hV hδ g ht hC hc hu hv).trans ?_
  have hi := inv_anti₀ (mul_pos hδ (cast_pos n)) hV
  have hl := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg l)) (Nat.cast_nonneg l))
      (show 0 ≤ 2*C by positivity)
  refine (add_le_add_left hl _).trans ?_
  change 2*C * (l*(l*(δ*(n:ℝ))⁻¹)) + (ε/3+c*((D/δ)^l*factorError Bool l (pinError N))) ≤ ε
  linarith only [(hB n ha).1,(hB N hb).2]
end Codes.Pinning
