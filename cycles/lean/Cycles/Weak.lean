module
public import Cycles.Cutoff

@[expose] public section
namespace Cycles
noncomputable section
open Finset Real Filter Topology
open scoped Classical

namespace Balls
variable {X : Type 1} (B : Balls X) (r : ℕ) (E : Set (B.Kind r))
  (x : RootSample X) (μ : B.Law)

def event := x.avg (fun a => if B.kind r a ∈ E then 1 else 0)

def prob := ∑' t, E.indicator (μ r) t

theorem event_sum (T : Finset (B.Kind r)) :
    (∑ t ∈ T, E.indicator (B.freq x r) t) ≤ B.event r E x := by
  have h : ∑ t ∈ T, E.indicator (B.freq x r) t =
      ∑ t ∈ T.filter (· ∈ E), B.freq x r t := by simp [Set.indicator,sum_filter]
  rw [h]
  unfold event RootSample.avg freq
  simp only [RootSample.avg,← Dist.sum]
  refine Dist.mono _ fun i => ?_
  let k := B.kind r (x.atRoot i)
  rw [sum_ite_eq (T.filter (· ∈ E)) k (fun _ => (1:ℝ))]
  simp only [mem_filter]
  split_ifs <;> grind

theorem event_compl : B.event r E x + B.event r Eᶜ x = 1 := by
  unfold event RootSample.avg
  rw [← Dist.add]
  refine (Dist.eq _ (g := fun _ => 1) ?_).trans (Dist.const _ _)
  intro i
  simp only [Set.mem_compl_iff]
  split_ifs <;> simp_all

variable {B r μ} {G : ℕ → RootSample X}

theorem event_lower (h : B.Converges G μ) (hm : HasSum (μ r) 1)
    {c : ℝ} (hc : c < B.prob r E μ) :
    ∀ᶠ j in atTop, c < B.event r E (G j) := by
  have ht : Tendsto (fun S : Finset (B.Kind r) => ∑ t ∈ S, E.indicator (μ r) t)
      atTop (𝓝 (B.prob r E μ)) := (hm.summable.indicator E).hasSum
  obtain ⟨T,hT⟩ := (ht.eventually (lt_mem_nhds hc)).exists
  have hl : Tendsto (fun j => ∑ t ∈ T, E.indicator (B.freq (G j) r) t)
      atTop (𝓝 (∑ t ∈ T, E.indicator (μ r) t)) := by
    apply tendsto_finsetSum
    intro t _
    by_cases he : t ∈ E
    · simpa only [Set.indicator_of_mem he] using h r t
    simp only [Set.indicator_of_notMem he]
    exact tendsto_const_nhds
  filter_upwards [hl.eventually (lt_mem_nhds hT)] with j hj
  exact lt_of_lt_of_le hj (event_sum ..)

theorem event_limit (h : B.Converges G μ) (hm : HasSum (μ r) 1) :
    Tendsto (fun j => B.event r E (G j)) atTop (𝓝 (B.prob r E μ)) := by
  rw [tendsto_order]
  refine ⟨fun _ => event_lower E h hm,?_⟩
  intro a ha
  have hc : B.prob r E μ + B.prob r Eᶜ μ = 1 := by
    have hs := (hm.summable.indicator E).hasSum.add (hm.summable.indicator Eᶜ).hasSum
    have he : (fun t => E.indicator (μ r) t + Eᶜ.indicator (μ r) t) = μ r := by
      funext t; by_cases ht : t ∈ E <;> simp [Set.indicator,ht]
    rw [he] at hs
    exact hs.unique hm
  filter_upwards [event_lower Eᶜ h hm (show 1-a < _ by linarith)] with j hj
  linarith only [hj,event_compl B r E (G j)]

end Balls

namespace Graph
variable {Gs : ℕ → Graph} {μ : Law}

/-- For unbounded degrees, tightness at each fixed radius is part of
convergence in law of the rooted balls. -/
structure Weak (Gs : ℕ → Graph) (μ : Law) : Prop where
  freq : Locally Gs μ
  total : ∀ r, HasSum (μ r) 1

def cutLaw (μ : Law) (d : ℕ) : Law :=
  fun r t => balls.prob (r+1)
    {k | balls.kind r ⟨k.out.graph.cutGraph d,k.out.root⟩ = t} μ

theorem cut_local (h : Weak Gs μ) (d : ℕ) :
    Locally (fun j => (Gs j).cutGraph d) (cutLaw μ d) := by
  intro r t
  let E : Set (balls.Kind (r+1)) := {k | balls.kind r ⟨k.out.graph.cutGraph d,k.out.root⟩ = t}
  refine (Balls.event_limit E h.freq (h.total _)).congr' (Eventually.of_forall fun j => ?_)
  unfold Balls.event Balls.freq RootSample.avg
  apply Dist.eq
  intro i
  let x := (Gs j).sample.atRoot i
  let y := (balls.kind (r+1) x).out
  have hs : (balls.iso (r+1)).r x y :=
    Quotient.exact (Quotient.out_eq (balls.kind (r+1) x)).symm
  change same (r+1) x y at hs
  obtain ⟨R,hR⟩ := hs
  have he : balls.kind r ⟨x.graph.cutGraph d,x.root⟩ =
      balls.kind r ⟨y.graph.cutGraph d,y.root⟩ := Quotient.sound (cut_iso d hR)
  have hf : balls.kind (r+1) x ∈ E ↔ balls.kind r (((Gs j).cutGraph d).sample.atRoot i) = t :=
    (congrArg (· = t) he.symm).to_iff
  dsimp only
  split
  next hx => rw [ite_eq_left (hf.mp hx)]
  next hx => rw [ite_eq_right (mt hf.mpr hx)]

end Graph
end
end Cycles
