module
public import Selection.Transport

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {k : ℕ} {W : (Fin k → Q) → ℝ}
  {a b t : ℝ} {μ ν : Trial Q} {p q r : Dist Q}
  {u : Fin k → Dist Q} {i j : Fin k}

variable {Ψ Φ : Statistic Q} {c ε h s z T : ℝ} {B : Trial Q → Trial Q}

structure Centered (Ψ : Statistic Q) : Prop where
  ct : Continuous Ψ
  zero : ∀ μ, av μ (atLaw Ψ μ) = 0

def evalStat (B : Trial Q → Trial Q) (Ψ : Statistic Q) (μ : Trial Q) :=
  av (B μ) (atLaw Ψ μ)

theorem Centered.eval_ct (h : Centered Ψ) (hb : Continuous B) :
    Continuous (evalStat B Ψ) :=
  av_vary (f := atLaw Ψ) hb h.ct

theorem Centered.const_zero : Centered (fun _ : State Q => 0) :=
  ⟨continuous_const,fun _ => av_const _ _⟩

theorem Centered.add (a : Centered Ψ) (b : Centered Φ) :
    Centered (fun z => Ψ z + Φ z) := by
  refine ⟨a.ct.add b.ct,fun μ => ?_⟩
  change av μ (fun x => atLaw Ψ μ x + atLaw Φ μ x) = _
  rw [av_add _ (atLaw_ct a.ct μ) (atLaw_ct b.ct μ),a.zero,b.zero,add_zero]

theorem Centered.eval_add (a : Centered Ψ) (b : Centered Φ)
    (B : Trial Q → Trial Q) (μ : Trial Q) :
    evalStat B (fun z => Ψ z + Φ z) μ = evalStat B Ψ μ + evalStat B Φ μ :=
  av_add _ (atLaw_ct a.ct μ) (atLaw_ct b.ct μ)

def witness (B : Trial Q → Trial Q) (g : Dist Q → ℝ) (s : ℝ) (z : State Q) :=
  s * (av z.1 g - av (B z.1) g) * (av z.1 g - g z.2)

theorem witness_centered (hb : Continuous B) {g : Dist Q → ℝ} (hg : Continuous g) (s : ℝ) :
    Centered (witness B g s) := by
  have hc : Continuous fun z : State Q => av z.1 g := (av_ct hg).comp continuous_fst
  refine ⟨(continuous_const.mul (hc.sub ((av_ct hg).comp (hb.comp continuous_fst)))).mul
    (hc.sub (hg.comp continuous_snd)),fun μ => ?_⟩
  change av μ (fun x => s * (av μ g - av (B μ) g) * (av μ g - g x)) = _
  rw [av_left,av_sub _ continuous_const hg,av_const,sub_self,mul_zero]

theorem witness_eval (B : Trial Q → Trial Q) {g : Dist Q → ℝ} (hg : Continuous g)
    (s : ℝ) (μ : Trial Q) :
    evalStat B (witness B g s) μ = s * (av μ g - av (B μ) g)^2 := by
  change av (B μ) (fun x => s * (av μ g - av (B μ) g) * (av μ g - g x)) = _
  rw [av_left,av_sub _ continuous_const hg,av_const,sq,mul_assoc]

/-- Every approximate fixed-law maximum admits one continuous centered test
    that charges all nonfixed competitors simultaneously. -/
theorem center_bound (hb : Continuous B) {J : Trial Q → ℝ} (hj : Continuous J)
    (hm : ∀ μ, B μ = μ → J μ ≤ c) (he : 0 < ε) :
    ∃ Ψ : Statistic Q, Centered Ψ ∧ ∀ μ, J μ ≤ c + ε + evalStat B Ψ μ := by
  let G := fun μ => J μ - (c+ε)
  let P := fun F : Trial Q → ℝ => ∃ Ψ, Centered Ψ ∧ F = evalStat B Ψ
  have hz : P (fun _ => 0) :=
    ⟨_,Centered.const_zero,funext fun _ => (av_const _ 0).symm⟩
  have ha (f g) (hf : P f) (hg : P g) : P (fun x => f x + g x) := by
    obtain ⟨Ψ,hΨ,rfl⟩ := hf
    obtain ⟨Φ,hΦ,rfl⟩ := hg
    exact ⟨_,hΨ.add hΦ,(funext (hΨ.eval_add hΦ B)).symm⟩
  suffices hh : ∃ f, P f ∧ ∀ μ, G μ ≤ f μ by
    obtain ⟨f,⟨Ψ,hΨ,rfl⟩,h⟩ := hh
    exact ⟨Ψ,hΨ,fun μ => sub_le_iff_le_add'.mp (h μ)⟩
  have hc : Continuous G := hj.sub continuous_const
  refine compact_majorant hc P hz ha fun μ hμ => ?_
  have hne : μ ≠ B μ := by
    intro hh
    unfold G at hμ
    linarith [hm μ hh.symm]
  obtain ⟨g,hg,hp⟩ := separate_av hne
  have hd : 0 < (av μ g - av (B μ) g)^2 := by rw [← sq_abs];positivity
  let m := (G μ+1) / (av μ g - av (B μ) g)^2
  have hm' : 0 < m := div_pos (by linarith) hd
  have hw := witness_centered hb hg m
  refine ⟨_,hw.eval_ct hb,fun x => ?_,⟨_,hw,rfl⟩,?_⟩
  · rw [witness_eval _ hg]
    exact mul_nonneg hm'.le (sq_nonneg _)
  rw [witness_eval _ hg,show m * (av μ g - av (B μ) g)^2 = G μ + 1 from div_mul_cancel₀ _ hd.ne']
  exact lt_add_one _

theorem Optimum.center (H : Window W a b) (ht : 0 ≤ T) (ho : Optimum p W T 0 c)
    (he : 0 < ε) :
    ∃ Ψ : Statistic Q, Centered Ψ ∧ ∀ μ, value p W T 0 μ ≤
      c + ε + evalStat (response p W T 0) Ψ μ := by
  have r := Valid.zero (S := Q) H.one
  have v : Varies fun _ : Trial Q => (0 : Rate Q) := r.fixed
  have hc : Continuous (response p W T 0) :=
    response_ct p continuous_const continuous_const continuous_id @v
      (fun _ => r) (fun _ => H.bound) (fun _ => ht)
  have hj : Continuous (value p W T 0) :=
    value_ct p continuous_const continuous_const continuous_id @v
      (fun _ => r) (fun _ => H.bound) (fun _ => ht)
  exact center_bound hc hj (fun _ hm => ho.le hm) he

end
end Selection

