module
public import Bethe.Coord
public import Bethe.Potts
public import Bethe.Conditioning

@[expose] public section
namespace Bethe.Model
noncomputable section
open Finset Real Graph
open scoped Classical

variable {G : Graph} (M : Model G) {F H A B D : Finset G.E} {e f : G.E} {i : G.V}

/-- The state consists of the open edge set and one binary color at each vertex. -/
abbrev Colored (G : Graph) := Finset G.E × (G.V → Bool)

/-- Independent Bernoulli colors indexed by the actual open components. -/
def clusterLaw (A : Finset G.E) (C : ↥(G.comps A)) : Dist Bool :=
  coin (spin M.c (∑ i ∈ C.val, M.b i))
    ((spin_allowed M.hc (sum_nonneg fun i _ => M.hb i)).unit M.hc)

def paint (A : Finset G.E) : Dist (G.V → Bool) :=
  (Dist.coords (M.clusterLaw A)).image fun σ => σ ∘ G.cluster A

def joint (F H : Finset G.E) : Dist (Colored G) :=
  (M.law F H).bind fun A => (M.paint A).image (Prod.mk A)

theorem joint_E (F H : Finset G.E) (f : Colored G → ℝ) :
    (M.joint F H).E f = (M.law F H).E fun A => (M.paint A).E fun σ => f (A,σ) := by
  simp only [joint,Dist.bind_E,Dist.image_E]

theorem paint_site (A : Finset G.E) (i : G.V) (f : Bool → ℝ) :
    (M.paint A).E (fun σ => f (σ i)) = mean (M.clr i A) f := by
  rw [paint,Dist.image_E]
  simp only [Function.comp_apply]
  rw [Dist.coord_marginal]
  exact mean_eq _ _

theorem paint_pair (e : G.E) (A : Finset G.E) (f : Bool × Bool → ℝ) :
    (M.paint A).E (fun σ => f (σ (G.left e),σ (G.right e))) = (M.pair e A).E f := by
  rw [paint,Dist.image_E]
  simp only [Function.comp_apply,pair]
  by_cases h : G.conn A (G.left e) (G.right e)
  · have he : G.cluster A (G.right e) = G.cluster A (G.left e) := Subtype.ext h.comp_eq.symm
    rw [ite_eq_left h,he,diagonal,Dist.image_E]
    exact Dist.coord_marginal (M.clusterLaw A) (G.cluster A (G.left e)) fun i => f (i,i)
  rw [ite_eq_right h]
  have hn : G.cluster A (G.left e) ≠ G.cluster A (G.right e) :=
    fun ht => h (comp_eq_iff.mp (congrArg Subtype.val ht))
  exact Dist.coord_pair _ hn f

/-- Pinning exactly the edges outside F, with H the set of open pins.
This is the conditional expectation in the original colored probability law. -/
theorem joint_conditional (hh : Disjoint F H)
    (he : 0 < (M.joint univ ∅).E fun z => if z.1 \ F = H then 1 else 0)
    (f : Colored G → ℝ) :
    (M.joint F H).E f =
      (M.joint univ ∅).E (fun z => if z.1 \ F = H then f z else 0) /
      (M.joint univ ∅).E (fun z => if z.1 \ F = H then 1 else 0) := by
  have ht (g : Colored G → ℝ) :
      (M.joint univ ∅).E (fun z => if z.1 \ F = H then g z else 0) =
      M.eventWeight F H (fun A => (M.paint A).E fun σ => g (A,σ)) / G.Z M.c M.b M.w := by
    rw [joint_E,conditional_law M (disjoint_empty_right univ)]
    · have h₀ : M.eventWeight univ ∅ (fun _ => 1) = G.Z M.c M.b M.w :=
        by simp [eventWeight,Z]
      rw [h₀];congr 1
      unfold eventWeight
      rw [sum_filter,sum_filter]
      apply sum_congr rfl
      intro A _
      by_cases h : A \ F = H <;> simp [h]
    simpa [eventWeight,Z] using Z_pos M.hc M.b M.hw
  rw [ht] at he
  simp only [Dist.const] at he
  have hz := Z_pos M.hc M.b M.hw
  have hp := (div_pos_iff_of_pos_right hz).mp he
  rw [joint_E,conditional_law M hh hp,ht,ht]
  simp only [Dist.const]
  rw [div_div_div_cancel_right₀ hz.ne']

def vertexBit (i : G.V) (z : Colored G) := up (z.2 i)
def edgeView (e : G.E) (z : Colored G) : Obs :=
  ((z.2 (G.left e),z.2 (G.right e)),decide (e ∈ z.1))

theorem joint_site (F H : Finset G.E) (i : G.V) :
    (M.joint F H).E (vertexBit i) = M.plusMean i F H := by
  simp only [joint_E,vertexBit,paint_site,yes_right,plusMean]

theorem joint_edge (F H : Finset G.E) (e : G.E) :
    (M.joint F H).image (edgeView e) = M.belief e F H := by
  apply Dist.ext_E
  intro f
  rw [Dist.image_E,joint_E,belief,Dist.bind_E]
  apply Dist.eq
  intro A
  rw [observe,tagged,Dist.image_E]
  exact M.paint_pair e A fun z => f (z,decide (e ∈ A))

end
end Bethe.Model
