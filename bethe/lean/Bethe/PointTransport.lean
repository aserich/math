module
public import Bethe.Routes

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable (T : Tree) {v u : T.V} {l q : List ℕ} {i j : ℕ}

def activePort (v : T.V) (i j : ℕ) := i ∈ T.ports v ∧ T.back v i = j

theorem activePort_meas (i j : ℕ) : MeasurableSet {v | T.activePort v i j} :=
  (T.mport i).inter (measurableSet_eq_fun (T.mr i) measurable_const)

theorem port_balance (i j : ℕ) {f : T.V → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ v, if T.activePort v i j then f v else 0 ∂T.μ) =
      ∫⁻ v, if T.activePort v j i then f (T.move v j) else 0 ∂T.μ := by
  let g (v : T.V) (k : ℕ) := if k = i ∧ T.back v k = j then f v else 0
  have hm (k : ℕ) : Measurable (fun v => g v k) :=
    Measurable.ite ((MeasurableSet.const _).inter (measurableSet_eq_fun (T.mr k) measurable_const))
      hf measurable_const
  have hs (v : T.V) (a b : ℕ) (u : ℕ → ℝ≥0∞) :
      (∑ k ∈ T.ports v, if k = a ∧ T.back v k = b then u k else 0) =
      if T.activePort v a b then u a else 0 := by
    simp [activePort,ite_and]
    grind
  calc
    _ = ∫⁻ v, T.star g v ∂T.μ := lintegral_congr fun v => (hs v i j (fun _ => f v)).symm
    _ = ∫⁻ v, T.star (T.flip g) v ∂T.μ := T.balance g hm
    _ = _ := by
      refine lintegral_congr fun v => ?_
      rw [← hs v j i (fun k => f (T.move v k))]
      exact sum_congr rfl fun k hk => by simp [flip,g,T.twice _ _ hk,and_comm]

def pairVisit (v : T.V) (l q : List ℕ) :=
  T.visits v l ∧ T.itinerary v l = q

theorem pairVisit_meas (l q : List ℕ) : MeasurableSet {v | T.pairVisit v l q} :=
  (T.mvisits l).inter (measurableSet_eq_fun (T.mitinerary l) measurable_const)

theorem pair_head (v : T.V) (l q : List ℕ) (i j : ℕ) :
    T.pairVisit v (i::l) (q ++ [j]) ↔
      T.activePort v i j ∧ T.pairVisit (T.move v i) l q ∧ avoids j l := by
  rw [pairVisit,T.visit_cons,itinerary,List.append_singleton_inj]
  unfold activePort pairVisit
  grind

theorem pair_last (v : T.V) (l q : List ℕ) (i j : ℕ) :
    T.pairVisit v (q ++ [j]) (i::l) ↔
      T.pairVisit v q l ∧ T.activePort (T.arrival v q) j i ∧ avoids j l := by
  rw [pairVisit,T.visit_last,T.itinerary_append]
  simp only [itinerary,activePort,pairVisit]
  grind

/-- Transport along a prescribed forward and return word. -/
theorem word_balance (l q : List ℕ) {f : T.V → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ v, if T.pairVisit v l q then f v else 0 ∂T.μ) =
      ∫⁻ v, if T.pairVisit v q l then f (T.arrival v q) else 0 ∂T.μ := by
  induction l generalizing q f with
  | nil =>
    cases q with
    | nil => rfl
    | cons j q => simp [pairVisit,itinerary]
  | cons i l ih =>
    induction q using List.reverseRecOn with
    | nil => simp [pairVisit,itinerary]
    | append_singleton q j _ =>
      let g := fun v => if T.activePort v j i ∧ avoids j l then f (T.move v j) else 0
      have hm : Measurable g :=
        Measurable.ite ((T.activePort_meas j i).inter (MeasurableSet.const _))
          (hf.comp (T.mm j)) measurable_const
      let F := fun v => if T.pairVisit (T.move v i) l q ∧ avoids j l then f v else 0
      have hF : Measurable F :=
        Measurable.ite (((T.pairVisit_meas l q).preimage (T.mm i)).inter (MeasurableSet.const _))
          hf measurable_const
      calc
        _ = ∫⁻ v, if T.activePort v i j then F v else 0 ∂T.μ :=
          lintegral_congr fun v => by rw [T.pair_head]; unfold F; grind
        _ = ∫⁻ v, if T.activePort v j i then F (T.move v j) else 0 ∂T.μ :=
          T.port_balance i j hF
        _ = ∫⁻ v, if T.pairVisit v l q then g v else 0 ∂T.μ := by
          refine lintegral_congr fun v => ?_
          by_cases h : T.activePort v j i
          · have e := T.reverse v j h.1
            rw [h.2] at e
            simp [g,F,e,h,ite_and]
          simp [g,h]
        _ = ∫⁻ v, if T.pairVisit v q l then g (T.arrival v q) else 0 ∂T.μ := ih q hm
        _ = _ := by
          refine lintegral_congr fun v => ?_
          rw [T.pair_last,T.arrival_append]
          simp only [g,arrival]
          grind

end
end Bethe.Tree
