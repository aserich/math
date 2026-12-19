module
public import Occupy.Joint
public import Occupy.Statement

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}
variable {A : Batch r s d}
variable {L h : ℕ} {e : Wire A}
open scoped Classical

theorem avoid_simple (A : Batch r s d) : avoid 1 A = simples A := by
  ext e
  simp [avoid,simples,simple_iff]

theorem avoid_all (A : Batch r s d) : avoid 0 A = univ := by
  refine filter_true_of_mem fun e _ R hr _ => ?_
  obtain ⟨hc,hl⟩ := in_short.mp hr
  exact hc.pos.not_ge hl

theorem wiring_law (P : Params r s d) (sub : (d:ℝ) < critical r s)
    (f : ℝ → ℝ) (hf : ∀ x, |f x| ≤ 1) (hl : ∀ x y, |f x - f y| ≤ |x-y|) :
    ∃ z, Tendsto (fun L => finiteLaw d (r+s) 0 L (fun _ : Fin 0 → ℕ => f)) atTop (𝓝 z) ∧
      Tendsto (fun X => av univ fun e => f (Y X e)) (large r s d) (𝓝 z) := by
  obtain ⟨z,hz,g⟩ := joint_limit P sub 0 (fun _ : Fin 0 → ℕ => f) (fun _ => hf) (fun _ => hl)
  exact ⟨z,hz,g.congr fun X => by simp only [jointLaw,normalized,avoid_all,E_Z P,Y]⟩

def graphTest (r s d n m : ℕ) (f : ℝ → ℝ) :=
  let U := graphs n m d (r+s)
  av U (fun G => f (graphZ r G / av U (graphZ r)))

theorem graphTest_eq (A : Batch r s d) (f : ℝ → ℝ) :
    jointLaw 1 (fun _ : Fin 0 → ℕ => f) A = graphTest r s d A.n A.m f := by
  have he : av (simples A) (Z A) = av (graphs A.n A.m d (r+s)) (graphZ r) := by
    rw [← simple_average]
    exact av_congr fun e he => (graphZ_wire (A:=A) ((mem_filter.mp he).2)).symm
  simp only [jointLaw,normalized,avoid_simple,he,graphTest]
  rw [← simple_average A (fun G => f (graphZ r G / _))]
  exact av_congr fun e hg => by rw [graphZ_wire (A:=A) ((mem_filter.mp hg).2)]

theorem graph_law (P : Params r s d) (sub : (d:ℝ) < critical r s)
    (f : ℝ → ℝ) (hf : ∀ x, |f x| ≤ 1) (hl : ∀ x y, |f x - f y| ≤ |x-y|) :
    ∃ z, Tendsto (fun L => finiteLaw d (r+s) 1 L (fun _ : Fin 0 → ℕ => f)) atTop (𝓝 z) ∧
      Tendsto (fun n => graphTest r s d n (d*n/(r+s)) f) (indices r s d) (𝓝 z) := by
  obtain ⟨z,hz,g⟩ := joint_limit P sub 1 (fun _ : Fin 0 → ℕ => f) (fun _ => hf) (fun _ => hl)
  exact ⟨z,hz,index_limit P (fun n m => graphTest r s d n m f) (g.congr fun X => graphTest_eq X f)⟩
end
end Occupy
