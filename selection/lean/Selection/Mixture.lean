module
public import Selection.GraphInfluence

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {X Q : Type} [TopologicalSpace X] [Fintype Q] {E : Eval X}
  {m : X → Trial Q} {p : Dist Q} {f : Dist Q → ℝ}

/-- Mixture of laws on the simplex. -/
def mixLaw (p : Dist Q) (E : Eval X) (m : X → Trial Q) : Trial Q :=
  lawOf p (fun f => E (fun x => av (m x) f))

theorem Mean.law_rule (r : Mean E) (hm : Continuous m) :
    UnitEval (fun f : Dist Q → ℝ => E (fun x => av (m x) f)) where
  add := by
    intro f g hf hg
    simp only [av_add _ hf hg]
    exact r.add ((av_ct hf).comp hm) ((av_ct hg).comp hm)
  left := by
    intro c f hf
    simp only [av_left]
    exact r.left c ((av_ct hf).comp hm)
  mono := by
    intro f g hf hg h
    exact r.mono ((av_ct hf).comp hm) ((av_ct hg).comp hm)
      fun _ => av_mono _ hf hg h
  one := by simp only [av_const,r.const]

theorem av_mixLaw (r : Mean E) (p : Dist Q) (hm : Continuous m) (hf : Continuous f) :
    av (mixLaw p E m) f = E (fun x => av (m x) f) :=
  av_lawOf p (r.law_rule hm) hf

theorem mixLaw_ct {Z : Type} [TopologicalSpace Z] {G : Z → Eval X}
    {M : Z → X → Trial Q} (p : Dist Q) (h : Varies G) (r : ∀ z, Mean (G z))
    (hm : Continuous (Function.uncurry M)) :
    Continuous fun z => mixLaw p (G z) (M z) := by
  refine law_ct fun f hf => ?_
  have hc : ∀ z, Continuous (M z) :=
    fun z => hm.comp (continuous_const.prodMk continuous_id)
  have he (z) := av_mixLaw (r z) p (hc z) hf
  simp only [he]
  exact h (f := fun z x => av (M z x) f) continuous_id ((av_ct hf).comp hm)

theorem mix_bary (r : Mean E) (hm : Continuous m) (h : ∀ x, Bary p (m x)) :
    Bary p (mixLaw p E m) := by
  intro i
  rw [av_mixLaw r p hm (Dist.continuous_apply i)]
  exact (congrArg E (funext fun x => h x i)).trans (r.const _)

theorem mix_constant (r : Mean E) (p : Dist Q) (μ : Trial Q) :
    mixLaw p E (fun _ => μ) = μ := by
  refine av_ext fun f hf => ?_
  rw [av_mixLaw r p continuous_const hf,r.const]

theorem mix_below (r : Mean E) (p : Dist Q) (hm : Continuous m) {ν : Trial Q}
    (h : ∀ x, Below (m x) ν) : Below (mixLaw p E m) ν := by
  intro f hf
  rw [av_mixLaw r p hm hf.ct,← r.const (av ν f)]
  exact r.mono ((av_ct hf.ct).comp hm) continuous_const fun x => h x f hf

theorem mixture_eq {I : Type} [Fintype I] (p : Dist Q) (q : Dist I) (y : I → Dist Q)
    (hf : Continuous f) :
    av (lawOf p (draw q y)) f = q.E fun i => f (y i) :=
  av_lawOf p (UnitEval.of_rules (draw_mean q y).toRules
    (draw_mean q y).pos (draw_mean q y).unit) hf

theorem batch_law_eq {I : Type} [Fintype I] (p : Dist Q) (q : Dist I) (y : I → Dist Q)
    (d : ℕ) {g : (Fin d → Dist Q) → ℝ} (hg : Continuous g) :
    batch (av (lawOf p (draw q y))) d g = batch q.E d (fun w => g (y ∘ w)) := by
  induction d with
  | zero => exact congrArg g (funext fun i => i.elim0)
  | succ d ih =>
    let m := lawOf p (draw q y)
    let G := fun v : Dist Q => batch (av m) d (fun w => g (Fin.cons v w))
    have hc : Continuous G := ((av_mean m).iid d).vary
      (f := fun v w => g (Fin.cons v w)) (hg.comp (consWord_ct _))
    rw [batch,batch,mixture_eq p q y hc]
    refine q.eq fun i => ?_
    unfold G
    rw [ih (g := fun w => g (Fin.cons (y i) w))
      (hg.comp ((consWord_ct d).comp (continuous_const.prodMk continuous_id)))]
    exact congrArg (batch q.E d) (funext fun w => congrArg g (funext fun j => by
      refine Fin.cases ?_ (fun _ => ?_) j <;> simp))

end
end Selection

