import Incidence.SixObjective
import Incidence.HalfBit
import Incidence.MultiEdge
open Selection Finset Filter Topology Real Sockets OnePool
open Codes.MET
noncomputable section
namespace Codes.Density.Xor
open Stability
variable {k : ℕ}


def within (lift tie : Bool) (x : State 6) :=
  (∀ i, Bary fair (x i)) ∧ (tie = true → ∀ i j, tags lift i = tags lift j → x i = x j)

theorem split (x : State 6) : ∃ a b, x = glue a b := by
  refine ⟨x ∘ l,x ∘ r,funext (for_ports (fun i => ?_) (fun i => ?_))⟩ <;> simp

theorem agree (lift tie : Bool) : within lift tie (glue (ends 0) (ends 1)) := by
  refine ⟨for_ports (fun i => by rw [gl];exact bec_mean _) (fun i => by rw [gr];exact bec_mean _),?_⟩
  intro _ i j h
  have he : node i = node j := by
    cases lift
    · simp [tags,Fin.ext_iff] at h; exact Fin.ext h
    · simp [tags] at h; rw [h]
  have hu : ∀ u, glue (ends 0) (ends 1) u = if node u = 0 then becLaw 0 else becLaw 1 :=
    for_ports (fun i => by simp [ends]) (fun i => by simp [ends])
  rw [hu i,hu j,he]

/-- The gap in Theorem 2 in the literal coordinates of Corollary 3,
including the optional equality of all the laws in each pool. -/
theorem six_ports (lift : Bool) :
    let V := MET.potential node check (tags lift) emptyL
    let B := DE node check (tags lift) emptyL
    let P := graph node check (tags lift) emptyL
    Tendsto (fun n => P.posteriorEntropy n / log 2) atTop (𝓝 0) ∧
    IsGreatest {z | ∃ x, B x = x ∧ V x = z} 0 ∧
    ∀ tie, IsGreatest {z | ∃ x, within lift tie x ∧ V x = z} (1/2) := by
  intro V B P
  have hfix : IsGreatest {z | ∃ x, B x = x ∧ V x = z} 0 := by
    obtain ⟨⟨a,b,h,h0⟩,hm⟩ := fixed_optimum lift
    refine ⟨⟨glue a b,(fixed _ _ _).mpr h,(identity _ _ _).trans h0⟩,?_⟩
    rintro z ⟨x,hx,hz⟩
    obtain ⟨s,t,rfl⟩ := split x
    exact hm ⟨s,t,(fixed _ _ _).mp hx,(identity _ _ _).symm.trans hz⟩
  refine ⟨?_,hfix,?_⟩
  · obtain ⟨z,hz,h0,_⟩ := MET.formula node check (tags lift) emptyL
      (b:=2) le_rfl (fun _ => Codes.Compare.atomic (blank (by norm_num)))
    rwa [show z = 0 from IsGreatest.unique hz hfix] at h0
  intro tie
  refine ⟨⟨glue (ends 0) (ends 1),agree _ _,(identity _ _ _).trans ?_⟩,?_⟩
  · simp [erase_formula]
  rintro _ ⟨x,_,rfl⟩
  obtain ⟨a,b,rfl⟩ := split x
  exact (identity _ _ _).trans_le (ceiling _ _ _)
end Codes.Density.Xor
