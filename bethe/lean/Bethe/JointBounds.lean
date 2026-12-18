module
public import Bethe.JointColor

@[expose] public section
namespace Bethe.Model
noncomputable section
open Finset Real Graph
open scoped Classical

variable {G : Graph} (M : Model G) {F H A B D : Finset G.E} {e f : G.E} {i : G.V}

def bondBit (e : G.E) (z : Colored G) : ℝ := if e ∈ z.1 then 1 else 0
def jointSum (z : Colored G) := (∑ e : G.E, bondBit e z) + ∑ i : G.V, vertexBit i z

def jointCov (P : Dist (Colored G)) (e : G.E) (u : Colored G → ℝ) :=
  P.E (fun z => bondBit e z * u z) - P.E (bondBit e) * P.E u

theorem cov_expose (S : Step G) (f : Colored G → ℝ) :
    jointCov (M.joint S.before S.H) S.e f =
      S.cov M (fun A => (M.paint A).E fun σ => f (A,σ)) := by
  have h (A : Finset G.E) : (M.paint A).E (fun σ => bondBit S.e (G:=G) (A,σ)) = S.bit A :=
    Dist.const (M.paint A) (S.bit A)
  have g (A : Finset G.E) :
      (M.paint A).E (fun σ => bondBit S.e (G:=G) (A,σ) * f (A,σ)) =
      S.bit A * (M.paint A).E (fun σ => f (A,σ)) := Dist.left (M.paint A) (fun σ => f (A,σ)) (S.bit A)
  simp only [jointCov,Step.cov,joint_E,h,g]

theorem paint_sum (A : Finset G.E) :
    (M.paint A).E (fun σ => jointSum (G:=G) (A,σ)) = M.total A := by
  have he : (∑ e : G.E, if e ∈ A then (1:ℝ) else 0) = bitMass (G:=G) A := by
    rw [← sum_filter,show univ.filter (· ∈ A) = A by ext; simp]
    simp [bitMass]
  simp only [jointSum,bondBit,he,Dist.add,Dist.const,Dist.sum,vertexBit,
    paint_site,yes_right,total]

/-- Lemma 7 with the actual bit--spin covariance in the colored law.
The free set F contains f. The identity joint_conditional applies to every
prescription of the remaining bits with positive probability. -/
theorem joint_separator {η : ℝ} {R : ℕ} (hη : 0 < η) (hη' : η ≤ 1) (hb : M.AtLeast η)
    (hr : 0 < R) (he : e ∈ F) (hh : Disjoint F H)
    (h : i ∉ G.ball (G.left e) (R+1)) :
    0 ≤ jointCov (M.joint F H) e (vertexBit i) ∧
    jointCov (M.joint F H) e (vertexBit i) ≤
      2 * coeff M.c / (η*R) * jointCov (M.joint F H) e jointSum := by
  let S : Step G := ⟨F.erase e,H,e,notMem_erase _ _,disjoint_left.mp hh he⟩
  have hf : S.before = F := insert_erase he
  have hs : jointCov (M.joint F H) e (vertexBit i) = S.cov M (M.clr i) := by
    have hu := M.cov_expose S (vertexBit i)
    simp only [hf,vertexBit,paint_site,yes_right] at hu
    exact hu
  have ht : jointCov (M.joint F H) e jointSum = S.cov M M.total := by
    have hu := M.cov_expose S jointSum
    simp only [hf,paint_sum] at hu
    exact hu
  rw [hs,ht]
  exact S.separator_cov M hη hη' hb hr h

/-- The normalized binary functional at the actual joint marginals of this model. -/
def jointLocal : ℝ :=
  let P := M.joint univ ∅
  let x := fun i => P.E (vertexBit i)
  let Y := fun e => P.image (edgeView e)
  (G.bulk M.c M.b x + ∑ e, ((Y e).H - h (x (G.left e)) - h (x (G.right e))
    + (Y e).E (fun z => energyBit M.c (M.w e) z - log (1+M.w e)))) / G.n

theorem joint_expression : M.jointLocal = M.actual := by
  simp only [jointLocal,joint_site,joint_edge,Dist.sub,Dist.const,actual_expression,actualEdge]
  simp only [add_sub_assoc]
  rfl

/-- Proposition 6, including the joint-distribution clause. -/
theorem joint_upper {d R : ℕ} (hd : G.bounded d) (hr : 0 < R) :
    M.pressure ≤ M.bethe + upperC d M.c * (eps R + G.badN (2*R+6)/G.n) ∧
    ∃ s : ℝ, ∃ hs : 0 ≤ s, s ≤ 2 * eps R ∧
      M.pressure - upperC d M.c * (eps R + G.badN (2*R+6)/G.n) ≤ (M.tilt s hs).jointLocal := by
  simp only [joint_expression]
  exact M.finite_upper hd hr

end
end Bethe.Model
