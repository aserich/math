module
public import Bethe.OrderResolution
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.FactorsThrough

@[expose] public section
namespace Bethe.OrderBall
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Labels

variable {A B : Branch} {x y : Input} {D : Scope} {τ σ : ℝ} {r k : ℕ} {u v : Mark}

theorem Seen.tag_eq (h : Seen τ u v) : tag D τ u = tag D τ v := by
  unfold tag Scope.tag
  rw [h.1,h.2.1]
  split
  next h' =>
    have hh : u.2.1 < τ := lt_of_not_ge (fun hn => by
      rw [← h.2.1] at h'
      exact (D.mono hn).not_gt h')
    rw [h.2.2 hh]
  rfl

theorem Match.record (h : Match τ r A B) : records D τ r A B := by
  induction r generalizing A B with
  | zero => exact congrArg D.P.mark h
  | succ r ih =>
    obtain ⟨hb,e,he⟩ := h
    exact records_step.mpr ⟨congrArg _ hb,e,fun i => ⟨(he i).1.tag_eq,ih (he i).2⟩⟩

theorem Same.observe_eq (h : Same r x y) : observe D r x = observe D r y := by
  have he : tag D x.1.2.1 x.1 = tag D y.1.2.1 y.1 := by
    refine h.1.tag_eq.trans ?_
    exact congrArg (fun n => D.tag n (D.P.mark y.1.1) y.1.2) (congrArg _ h.1.2.1)
  exact observe_iff.mpr ⟨he,h.2.imp (fun g => ⟨g.1.record,g.2.record⟩)
    fun g => ⟨g.1.record,g.2.record⟩⟩

theorem same_iff : Same r x y ↔ sequence r x = sequence r y :=
  ⟨fun h => funext fun _ => h.observe_eq,identify_input⟩

theorem mtag (D : Scope) : Measurable (Function.uncurry (tag D)) :=
  meas_select (f:=fun z : ℝ × Mark => fun n => D.tag n (D.P.mark z.2.1) z.2.2)
    (fun n => (D.tag_meas n).comp
      ((D.P.meas.comp measurable_snd.fst).prodMk measurable_snd.snd))
    (D.mb.comp measurable_fst)

theorem mnext (i : ℕ) : Measurable fun A : Branch => next A i :=
  Measurable.of_eval fun l => measurable_pi_apply (i::l)

theorem mcode (D : Scope) (r : ℕ) :
    Measurable fun z : ℝ × Branch => code D z.1 r z.2 := by
  have h₀ : Measurable fun z : ℝ × Branch => field z.2 :=
    ((measurable_pi_apply []).comp measurable_snd).fst
  induction r with
  | zero => exact D.P.meas.comp h₀
  | succ r ih =>
    refine meas_bag (F:=fun z : ℝ × Branch => sons z.2) (c:=fun z => D.P.mark (field z.2))
      (f:=fun z i => (tag D z.1 (bond z.2 i),code D z.1 r (next z.2 i)))
      ((measurable_pi_apply []).comp measurable_snd).snd.fst (D.P.meas.comp h₀) ?_
    intro i
    have hm : Measurable fun z : ℝ × Branch => bond z.2 i :=
      (measurable_pi_apply i).comp ((measurable_pi_apply []).comp measurable_snd).snd.snd
    exact ((mtag D).comp (measurable_fst.prodMk hm)).prodMk
      (ih.comp (measurable_fst.prodMk ((mnext i).comp measurable_snd)))

theorem mobserve (D : Scope) (r : ℕ) : Measurable (observe D r) := by
  have ht : Measurable fun x : Input => x.1.2.1 := measurable_fst.snd.fst
  have hl := (mcode D r).comp (ht.prodMk measurable_snd.fst)
  have hr := (mcode D r).comp (ht.prodMk measurable_snd.snd)
  exact meas_discrete number (((mtag D).comp (ht.prodMk measurable_fst)).prodMk
    ((hl.min hr).prodMk (hl.max hr)))

theorem msequence (r : ℕ) : Measurable (sequence r) :=
  Measurable.of_eval fun n => mobserve (lens n) r

/-- Borel separation, applied to all real-valued edge-ball data.
No continuity requirement on the rule and no exclusion of ties. -/
theorem descend {E : Set Input} (hm : MeasurableSet E)
    (hi : ∀ {x y}, Same r x y → (x ∈ E ↔ y ∈ E)) :
    ∃ B, MeasurableSet B ∧ sequence r ⁻¹' B = E := by
  have hd : Disjoint (sequence r '' E) (sequence r '' Eᶜ) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,h⟩
    exact hy ((hi (identify_input h)).mpr hx)
  have : StandardBorelSpace (ℕ → Mark) :=
    StandardBorelSpace.pi_countable (α:=fun _ : ℕ => Mark)
  have : StandardBorelSpace (Finset ℕ × (ℕ → Mark)) := by apply StandardBorelSpace.prod
  have : StandardBorelSpace (ℝ × Finset ℕ × (ℕ → Mark)) := by apply StandardBorelSpace.prod
  have : StandardBorelSpace Branch :=
    StandardBorelSpace.pi_countable (α:=fun _ : List ℕ => ℝ × Finset ℕ × (ℕ → Mark))
  have : StandardBorelSpace Input := by
    unfold Input
    apply StandardBorelSpace.prod
  obtain ⟨B,h₁,h₂,h₃⟩ := (hm.analyticSet_image (msequence r)).measurablySeparable
    (hm.compl.analyticSet_image (msequence r)) hd
  refine ⟨B,h₃,Set.ext fun a => ⟨fun h => ?_,fun hh => h₁ ⟨a,hh,rfl⟩⟩⟩
  by_contra hn
  exact Set.disjoint_left.mp h₂.symm h ⟨a,hn,rfl⟩

theorem factor {p : Input → ℝ} (hm : Measurable p)
    (hi : ∀ {x y}, Same r x y → p x = p y) :
    ∃ f : (ℕ → ℕ) → ℝ, Measurable f ∧ p = f ∘ sequence r := by
  have hp : Measurable[MeasurableSpace.comap (sequence r) inferInstance] p := by
    intro E hE
    exact descend (r:=r) (hm hE) fun h => by simp only [Set.mem_preimage,hi h]
  exact hp.exists_eq_measurable_comp

end
end Bethe.OrderBall
