module
public import OddSpin.Toss

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Literal
noncomputable section
open OddSpin.Tree OddSpin.OneStep OddSpin.Layer Set


variable {Ω S Ω' S' : Type} [MeasurableSpace Ω] [MeasurableSpace S]
  [MeasurableSpace Ω'] [MeasurableSpace S']
  {Y : Base Ω' S'} {X : Base Ω S} {t : Tilt Ω S}
  {n : ℕ}

def inputs (X : Base Ω S) (w : Fin n → Ω) (r : Fin n → Bool) (s : Fin n → S) :=
  fun i => sign (r i)*X.spin (w i) (s i)

def factorsAt (X : Base Ω S) (w : Fin n → Ω) (s : Fin n → S) :=
  fun i => X.spin (w i) (s i)

lemma Samples.signed (R : Samples Y X t) (w : Ω') (r : Bool)
    {g : ℝ → ℝ} (hg : Measurable g) (hC : ∃ C, ∀ x, |x| ≤ 1 → |g x| ≤ C) :
    (∫ y, g (sign r*Y.spin w y) ∂Y.inner) =
      ∫ s, mix (sign r*t.bias (R.root w) s)
        (g (X.spin (R.root w) s)) (g (-X.spin (R.root w) s)) ∂X.inner := by
  obtain ⟨C,hC⟩ := hC
  rw [R.law_leaf w (fun z => g (sign r*z)) (by fun_prop)
    ⟨C,fun x hx => hC _ (by simpa [abs_mul] using hx)⟩]
  cases r <;> simp [sign,mix_sign]

lemma inputs_bound (X : Base Ω S) (w : Fin n → Ω) (r : Fin n → Bool)
    (s : Fin n → S) (i) : |inputs X w r s i| ≤ 1 := by
  simpa [inputs, abs_mul] using X.bound (w i) (s i)

@[fun_prop] lemma inputs_meas {A : Type} [MeasurableSpace A] (w : Fin n → Ω)
    (r : Fin n → Bool) {s : A → Fin n → S} (hs : Measurable s) :
    Measurable (fun i => inputs X w r (s i)) := by unfold inputs;fun_prop

lemma Samples.independent (R : Samples Y X t) (w : Fin n → Ω') (r : Fin n → Bool)
    {g : (Fin n → ℝ) → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ x, (∀ i, |x i| ≤ 1) → |g x| ≤ C) :
    (∫ y, g (inputs Y w r y) ∂seeds Y n) =
      ∫ s, toss (factorsAt X (R.root ∘ w) s) (orient t (R.root ∘ w) r s) g ∂seeds X n := by
  induction n with
  | zero =>
    have he (u : Fin 0 → ℝ) : u = 0 := Subsingleton.elim _ _
    have ht (x q : Fin 0 → ℝ) : toss x q g = g 0 := by
      unfold toss
      simp only [he]
      rw [←Finset.sum_mul,OneStep.weight_sum,one_mul]
    simp only [he,ht,integral_const,probReal_univ,one_smul]
  | succ n ih =>
    let w' i := w (Fin.succ i)
    let r' i := r (Fin.succ i)
    let u y := sign (r 0)*Y.spin (w 0) y
    let x s := X.spin (R.root (w 0)) s
    let v s := sign (r 0)*t.bias (R.root (w 0)) s
    let F (s : S) (y : Fin n → ℝ) :=
      mix (v s) (g (push (x s) y)) (g (push (-x s) y))
    have hx (s) : |x s| ≤ 1 := X.bound _ _
    have hv (s) : |v s| ≤ 1 := sign_bias (abs_sign _).le (t.bound _ _)
    have hF (s y) (hy : ∀ i, |y i| ≤ 1) : |F s y| ≤ C :=
      mix_bound (hv s) (hC _ (push_bound (hx s) hy))
        (hC _ (push_bound (by simpa using hx s) hy))
    have hFm : Measurable (Function.uncurry F) := by
      unfold Function.uncurry F v x; fun_prop
    have hu (z : S' × (Fin n → S')) :
        inputs Y w r (push z.1 z.2) = push (u z.1) (inputs Y w' r' z.2) := by
      funext i;cases i using Fin.cases <;> simp [inputs,u,w',r']
    have hvv (z : S × (Fin n → S)) :
        toss (factorsAt X (R.root ∘ w) (push z.1 z.2))
          (orient t (R.root ∘ w) r (push z.1 z.2)) g =
        toss (factorsAt X (R.root ∘ w') z.2) (orient t (R.root ∘ w') r' z.2) (F z.1) := by
      unfold F
      rw [←toss_push]
      congr 1 <;> funext i <;> cases i using Fin.cases <;>
        simp [factorsAt,orient,x,v,w',r']
    let W (z : S × (Fin n → S')) := F z.1 (inputs Y w' r' z.2)
    have hi : Integrable W (X.inner.prod (seeds Y n)) :=
      int_bdd (hFm.comp (measurable_fst.prodMk (inputs_meas _ _ measurable_snd)))
        (fun z => hF _ _ (inputs_bound _ _ _ _))
    rw [show seeds Y (n+1) = Measure.pi (fun _ : Fin (n+1) => Y.inner) from rfl,split_int,
      show seeds X (n+1) = Measure.pi (fun _ : Fin (n+1) => X.inner) from rfl,split_int]
    have hi₀ : Integrable (fun z : S' × (Fin n → S') => g (inputs Y w r (push z.1 z.2)))
        (Y.inner.prod (seeds Y n)) := int_bdd (by fun_prop)
          (fun z => hC _ (inputs_bound _ _ _ _))
    have hi₁ : Integrable (fun z : S × (Fin n → S) => toss (factorsAt X (R.root ∘ w) (push z.1 z.2))
          (orient t (R.root ∘ w) r (push z.1 z.2)) g) (X.inner.prod (seeds X n)) :=
      int_bdd (by unfold factorsAt orient;fun_prop) (fun z => toss_bound
        (fun _ => X.bound _ _) (orient_bdd _ _ _ _) hC)
    rw [←show seeds Y n = Measure.pi (fun _ : Fin n => Y.inner) from rfl,←show seeds X n = Measure.pi (fun _ : Fin n => X.inner) from rfl]
    trans ∫ z, W z ∂X.inner.prod (seeds Y n)
    · rw [integral_prod_symm _ hi₀,integral_prod_symm _ hi]
      apply integral_congr_ae
      filter_upwards with y
      simp_rw [fun x => hu (x,y)]
      exact R.signed (w 0) (r 0) (g:=fun a => g (push a (inputs Y w' r' y)))
        (by fun_prop) ⟨C,fun a ha => hC _ (push_bound ha (inputs_bound _ _ _ _))⟩
    · rw [integral_prod _ hi,integral_prod _ hi₁]
      apply integral_congr_ae
      filter_upwards with s
      simp_rw [fun x => hvv (s,x)]
      exact ih w' r' (g:=F s) (hFm.comp (measurable_const.prodMk measurable_id)) (hF s)

end
end OddSpin.Literal
