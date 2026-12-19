module
public import OddSpin.SampledSpin

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Literal
noncomputable section
open OddSpin.Tree OddSpin.OneStep OddSpin.Layer Set


variable {Ω S Ω' S' : Type} [MeasurableSpace Ω] [MeasurableSpace S]
  [MeasurableSpace Ω'] [MeasurableSpace S']
  {Y : Base Ω' S'} {X : Base Ω S} {t : Tilt Ω S}
  {n : ℕ}

variable {a m : ℝ} {e f : Bool}

lemma value_at_bound (h : OneStep.Small a m) {x : Fin n → ℝ} (hx : ∀ i, |x i| ≤ 1) :
    |valueAt a x ^ m| ≤ upper n := by
  have ht := (bounds_values h (x:=fun i => a*x i) (fun i => h.scaled (hx i))
    (fun _ => false)).1
  have he := value_equal (a:=a) x (fun _ => false)
  simp only [sign,one_mul] at he
  rw [←he] at ht
  exact abs_le.mpr ⟨by linarith [ht.1,ht.2,lower_pos n],ht.2⟩

lemma integrate_pair (h : OneStep.Small a m) (i j : Ω) (w : Fin n → Ω)
    (r : Fin n → Bool) (s : Fin n → S) :
    (∫ u, bg m (factors X a w s) (orient t w r s)
      (fun z => pairIntegrand X t a m z (sign e) (sign f) i j u) ∂X.inner.prod X.inner) =
      bg m (factors X a w s) (orient t w r s)
        (pairPower X t a m (sign e) (sign f) i j) := by
  have hi (b : Fin n → Bool) := pairIntegrand_int X t h
    (bounds_values h (factors_bdd X h w s) b).2 (abs_sign e).le (abs_sign f).le i j
  unfold bg pairPower
  rw [integral_finsetSum _ (fun b _ => ((hi b).const_mul _).const_mul _)]
  simp_rw [integral_const_mul]

lemma Samples.star (R : Samples Y X t) (h : OneStep.Small a m)
    (i j : Ω') (w : Fin n → Ω') (e f : Bool) (r : Fin n → Bool) :
    (∫ y, valueAt a (inputs Y (push i (push j w)) (push e (push f r)) y)^m
        ∂seeds Y (n+2)) =
    starPower X t a m (sign e) (sign f) (R.root i) (R.root j) (R.root ∘ w) r := by
  let W := R.root ∘ (push i (push j w))
  let v := push e (push f r)
  let F (s : Fin (n+2) → S) := toss (factorsAt X W s) (orient t W v s)
    (fun x => valueAt a x ^ m)
  have hm : Measurable F := by unfold F factorsAt orient valueAt;fun_prop
  have hC (s) : |F s| ≤ upper (n+2) :=
    toss_bound (fun _ => X.bound _ _) (orient_bdd _ _ _ _) (fun _ hx => value_at_bound h hx)
  have hi : Integrable (fun z => F (extend z)) ((X.inner.prod X.inner).prod (seeds X n)) :=
    int_bdd (hm.comp (extend_law X.inner n).measurable) (fun z => hC _)
  rw [R.independent _ _ (g:=fun x => valueAt a x ^ m)
    (by unfold valueAt;fun_prop) (fun _ hx => value_at_bound h hx)]
  change (∫ s, F s ∂Measure.pi (fun _ => X.inner)) = _
  rw [←(extend_law X.inner n).map_eq,
    integral_map (extend_law X.inner n).measurable.aemeasurable hm.aestronglyMeasurable,
    ←show seeds X n = Measure.pi (fun _ : Fin n => X.inner) from rfl,integral_prod_symm _ hi]
  unfold starPower integrate
  apply integral_congr_ae
  filter_upwards with s
  rw [←integrate_pair h]
  apply integral_congr_ae
  filter_upwards with u
  have h₀ : factorsAt X W (extend (u,s)) =
      push (X.spin (R.root i) u.1) (push (X.spin (R.root j) u.2)
        (factorsAt X (R.root ∘ w) s)) := by
    funext l
    cases l using Fin.cases with
    | zero => simp [factorsAt,W,extend]
    | succ l => cases l using Fin.cases <;> rfl
  have h₁ : orient t W v (extend (u,s)) =
      push (sign e * t.bias (R.root i) u.1) (push (sign f * t.bias (R.root j) u.2)
        (orient t (R.root ∘ w) r s)) := by
    funext l
    cases l using Fin.cases with
    | zero => simp [orient,W,extend,v]
    | succ l => cases l using Fin.cases <;> rfl
  unfold F
  rw [h₀,h₁,toss_pair (x:=factorsAt X (R.root ∘ w) s) h (fun _ => X.bound _ _)]
  rfl

end
end OddSpin.Literal
