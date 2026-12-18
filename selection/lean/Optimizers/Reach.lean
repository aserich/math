module
public import Optimizers.Exchange
public import Mathlib.MeasureTheory.Measure.Support

@[expose] public section
namespace Selection.Optimizers
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L K : Rate Q} {μ ν : Trial Q} {v : Q → ℝ}
variable {N m : ℕ} {h δ s ε T z r opt : ℝ} {Ψ : Statistic Q}
variable {J : Type} [Fintype J] {V : J → Q → ℝ}

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {E : Eval X} {G : Eval Y} {x : X} {y : Y}

/-- Support expressed only in terms of continuous nonnegative tests.
    It works both for finite measures and for the intensity functional. -/
def Reached (E : Eval X) (x : X) :=
  ∀ f : X → ℝ, Continuous f → 0 ≤ f → 0 < f x → 0 < E f

theorem reached_closed (E : Eval X) : IsClosed {x | Reached E x} := by
  simp only [Reached,Set.ofPred_forall]
  refine isClosed_iInter fun f => isClosed_iInter fun h => isClosed_iInter fun hf => ?_
  by_cases he : 0 < E f
  · simp [he]
  simpa only [he,imp_false,not_lt] using (isClosed_le h (continuous_const (y:=0)))

theorem reached_pair (g : Regular G) (hg : Supports G Set.univ)
    (hx : Reached E x) (hy : Reached G y) : Reached (pair E G) (x,y) := by
  intro f hf hn hp
  have hc : Continuous fun u => G fun v => f (u,v) :=
    g.fixed continuous_id hf
  exact hx _ hc (fun u => hg (hf.comp (continuous_const.prodMk continuous_id)) (fun v _ => hn _))
    (hy _ (hf.comp (continuous_const.prodMk continuous_id)) (fun v => hn _) hp)

theorem reached_push {f : X → Y} (hf : Continuous f) (hx : Reached E x) :
    Reached (push E f) (f x) :=
  fun _ hg hn hp => hx _ (hg.comp hf) (fun _ => hn _) hp

theorem reached_list (r : Regular E) (h : Supports E Set.univ)
    {u : Fin n → X} (hu : ∀ i, Reached E (u i)) : Reached (batch E n) u := by
  induction n with
  | zero =>
    rw [show u = Fin.elim0 by ext i; exact Fin.elim0 i]
    exact fun _ _ _ a => a
  | succ n ih =>
    have h' : Supports (batch E n) Set.univ :=
      fun h₁ h₂ => h.batch_s r n h₁ (fun x _ => h₂ x trivial)
    have ht := ih (u:=Fin.tail u) (fun i => hu i.succ)
    have he := reached_push (consWord_ct n) (reached_pair (r.batch_reg n) h' (hu 0) ht)
    simpa only [batch_next,consWord,Fin.cons_self_tail] using he

theorem in_support {x : Dist Q} (h : x ∈ (μ : Measure (Dist Q)).support) :
    Reached (av μ) x := by
  intro f hf hn hp
  have ha := av_support μ hf (fun p _ => hn p)
  refine ha.lt_of_ne (fun he => ?_)
  have hz := (integral_eq_zero_iff_of_nonneg hn
    (hf.integrable_of_hasCompactSupport (.of_compactSpace _))).mp he.symm
  have hz' : f x = 0 := Measure.support_subset_of_isClosed
    (isClosed_eq hf continuous_const) hz h
  exact hp.ne hz'.symm

theorem alternative (μ : Trial Q) (p : Dist Q) :
    μ = pureLaw p ∨ ∃ x, Reached (av μ) x ∧ x ≠ p := by
  by_cases h : ∃ x, Reached (av μ) x ∧ x ≠ p
  · exact Or.inr h
  left
  apply av_ext
  intro f _
  rw [av_pure]
  refine Eq.trans ?_ (av_const μ (f p))
  apply integral_congr_ae
  filter_upwards [Measure.support_mem_ae] with x hx
  exact congrArg f (by_contra fun hxp => h ⟨x,in_support hx,hxp⟩)

end
end Selection.Optimizers
