module
public import Sockets.Branch

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} [Fintype S] [Fintype Q] {k d : ℕ} {a b C c t δ ε η : ℝ}
  {M : Model S Q k} {tag : Fin k → Y} {p : Dist S} {μ ν : Fin k → Trial Q} {i j : Fin k}

variable {ρ : Pattern k} {u : Fin (k+1) → Inputs Q k}
  {U : (Fin k → Trial Q) → Dist S → ℝ} {w : Ports k → Dist Q}

variable {X : Type} [Fintype X] {P : Fin k → Dist (Option (Fin k))} {R : Routing k}
  {L : Dist X} {v : X → Inputs Q k}

def Represents (μ : Fin k → Trial Q) (L : Dist X) (v : X → Inputs Q k) :=
  Same (inputs μ) (push L.E v)

variable [DecidableEq Y]

theorem Ready.route_choice (l : Ready M tag b) (h : Choice P M.routing t)
    (hv : Represents μ L v) (j : Fin k) :
    Same (receive M (stage Q k t) μ j) (assigned M P L v j) := by
  constructor
  intro f hf
  let g (u : Q → ℝ) := f (u ∘ M.port j)
  have hc : Continuous g := hf.comp (continuous_pi fun i => continuous_apply (M.port j i))
  have he (i : Fin k) :
      message M.factor μ i g = L.E (fun x => testAt M.factor (v x) i g) :=
    hv.test _ (Varies.ct (testAt_var l.fac.toRegular i) hc)
  change (M.routing j).E (fun i => (sent M (stage Q k t) μ i) g) =
    ((P j).prod L).E (fun z => offering M v j z f)
  rw [Dist.prod_E,h.eval]
  simp only [sent,stage,Pi.smul_apply,Pi.add_apply,smul_eq_mul,he,Dist.add,Dist.const,
    Dist.left,offering,Sockets.incomingAt,Option.elim_none,Option.elim_some,pull_apply]
  rfl

omit [Fintype S] [DecidableEq Y] in
theorem stack_match {D E : Fin d → Rate S} (h : ∀ i, Chan (D i) b)
    (he : ∀ i, Same (D i) (E i)) : Same (stack D) (stack E) :=
  ⟨fun _ hf => (tensor_match (fun i => (h i).toMean) he).test _ (hf.comp (word_ct d))⟩

omit [Fintype S] [DecidableEq Y] in
theorem omitted_match {D E : Fin k → Rate S} (he : ∀ i, Same (D i) (E i)) (j i : Fin k) :
    Same (omitAt D j i) (omitAt E j i) := by
  by_cases h : i=j
  · rw [h,omitAt,omitAt,Function.update_self,Function.update_self]
    exact ⟨fun _ _ => rfl⟩
  rw [omitAt,omitAt,Function.update_of_ne h,Function.update_of_ne h]
  exact he i

omit [Fintype X] in
theorem Ready.offer_block (l : Ready M tag b) (v : X → Inputs Q k) (i : Fin k)
    (z : Option (Fin k) × X) :
    Block (offering M v i z) b := l.incomingAt _ _ _

theorem Ready.assigned_block (l : Ready M tag b) (P : Fin k → Dist (Option (Fin k)))
    (L : Dist X) (v : X → Inputs Q k) (i : Fin k) :
    Block (assigned M P L v i) b := pick_block _ l.ge (l.offer_block v i)

theorem Ready.single_choice (l : Ready M tag b) (h : Choice P M.routing t)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hv : Represents μ L v) :
    (joint P).E (fun ρ => (iid L k).E (fun w => rootSingle M ρ (v ∘ w))) =
      F M (sent M (stage Q k t) μ) := by
  rw [pair_average P L (fun ρ w => rootSingle M ρ (v ∘ w))]
  have hh := stack_match (l.sound.receive_chan (stage_allowed Q k l.ge ht) μ)
    (l.route_choice h hv)
  refine Eq.trans ?_ (same_gain (same_left M.localObs hh) M.prior).symm
  exact (mix_gain (fun i => (P i).prod L) (U := offering M v)
    (fun i x => (l.offer_block v i x).atom) l.loc.atom M.prior).symm

theorem Ready.hole_choice (l : Ready M tag b) (h : Choice P M.routing t)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hv : Represents μ L v)
    (j : Fin k) {f : Dist S → ℝ} (hf : Continuous f) :
    (joint P).E (fun ρ => (iid L k).E (fun w =>
      idleFee (ρ j) * rootObserve M ρ (v ∘ w) f)) =
      (1-t) * av (hole M.prior M.localObs (receive M (stage Q k t) μ) j) f := by
  let H (D : Fin k → Rate S) := av (singleOut M D) f
  have he (w : Fin k → X) : (joint P).E (fun ρ =>
      idleFee (ρ j) * rootObserve M ρ (v ∘ w) f) =
      (1-t) * (joint P).E fun ρ => H (omitAt (Sockets.routedIn M ρ (v ∘ w)) j) :=
    h.omit M j _ H
  rw [Dist.swap]
  simp only [he,Dist.left]
  rw [Dist.swap,pair_average P L (fun ρ w => H (omitAt (Sockets.routedIn M ρ (v ∘ w)) j))]
  refine congrArg ((1-t)*·) ?_
  have h1 := omit_chan l.ge (l.sound.receive_chan (stage_allowed Q k l.ge ht) μ) j
  have h2 := omit_chan l.ge (fun i => (l.assigned_block P L v i).toChan) j
  have hx := same_out (l.loc.both (stack_chan l.ge h1)) (l.loc.both (stack_chan l.ge h2))
    (same_left _ (stack_match h1 (omitted_match (l.route_choice h hv) j))) M.prior
  rw [hole,hx,assigned_omit]
  let R (i : Fin k) (z : Option (Fin k) × X) :=
    if i=j then (skipObs : Rate S) else offering M v i z
  have hr (i z) : Block (R i z) b := by
    unfold R
    split
    · exact blank l.ge
    exact l.offer_block _ _ _
  refine Eq.trans ?_ (mix_out (fun i => (P i).prod L) l.ge hr l.loc M.prior hf).symm
  refine Dist.eq _ fun z => ?_
  rw [omit_offering]
  rfl

end
end Sockets

