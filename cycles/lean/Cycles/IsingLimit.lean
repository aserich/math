module
public import Cycles.IsingBalls

@[expose] public section
namespace Cycles
noncomputable section
open Real Finset Filter Topology Graph
open scoped Classical

variable {Gs : ℕ → Graph} {μ : Law}

theorem Graph.Sofic.weak (h : Sofic Gs μ) : Weak Gs μ := by
  refine ⟨h.1,fun r => ?_⟩
  obtain ⟨d,hd⟩ := h.2
  have hf := finite_types hd r
  have ht := Balls.tendsto (r := r) h.1 (finite_types hd) (f := fun _ => 1) (fun _ _ _ => rfl)
  have hh : ∑ t ∈ hf.toFinset, μ r t = 1 := by
    rw [Balls.finite_eval h.1 hf] at ht
    simp only [RootSample.avg,Dist.const,mul_one] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  rw [← hh]
  exact hasSum_sum_of_ne_finset_zero fun _ hn => Balls.outside h.1 (mt hf.mem_toFinset.mpr hn)

namespace Ising

variable (M : Model)
def markedLaw (μ : Law) : System.Law 1 :=
  fun r t => balls.prob r {k | (System.balls 1).kind r (liftRoot M k.out) = t} μ

theorem local_limit (h : Weak Gs μ) :
    System.Locally (fun j => system M (Gs j)) (markedLaw M μ) := by
  intro r t
  let E : Set (balls.Kind r) := {k | (System.balls 1).kind r (liftRoot M k.out) = t}
  refine (Balls.event_limit E h.freq (h.total r)).congr' (Eventually.of_forall fun j => ?_)
  unfold Balls.event Balls.freq RootSample.avg
  apply Dist.eq
  intro i
  let x := (Gs j).sample.atRoot i
  let y := (balls.kind r x).out
  have hs : (balls.iso r).r x y := Quotient.exact (Quotient.out_eq (balls.kind r x)).symm
  change same r x y at hs
  obtain ⟨R,hR⟩ := hs
  have he : (System.balls 1).kind r (liftRoot M x) = (System.balls 1).kind r (liftRoot M y) :=
    Quotient.sound (lift_iso M hR)
  have hf : balls.kind r x ∈ E ↔
      (System.balls 1).kind r ((system M (Gs j)).sample.atRoot i) = t :=
    (congrArg (· = t) he.symm).to_iff
  dsimp only
  split
  next hx => rw [ite_eq_left (hf.mp hx)]
  next hx => rw [ite_eq_right (mt hf.mpr hx)]

/-- Extended Ising model, including arbitrary real fields h + k deg(v). -/
theorem locality (h : Sofic Gs μ) (hβ : 0 ≤ M.β) :
    Tendsto (fun j => pressure M (Gs j)) atTop (𝓝 (System.pressure (markedLaw M μ))) := by
  obtain ⟨d,hd⟩ := h.2
  have ht := System.formula (Gs := fun j => system M (Gs j))
    (fun j => adm M _ hβ (hd j)) (two_tables M Gs) (local_limit M h.weak)
  simpa only [pressure_eq] using ht

theorem ui_locality (h : Weak Gs μ) (hu : DegreeUI Gs) (hβ : 0 ≤ M.β) :
    Tendsto (fun j => pressure M (Gs j)) atTop
      (𝓝 (limUnder atTop (fun d => System.pressure (markedLaw M (cutLaw μ d))))) :=
  (via_cutoff h hu (pressure M) (fun ν => System.pressure (markedLaw M ν))
    (show 0 ≤ bound M by unfold bound; positivity) (stable M) (fun hs => locality M hs hβ)).2

end Ising
end
end Cycles
