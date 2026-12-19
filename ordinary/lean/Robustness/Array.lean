module
public import Robustness.Local

@[expose] public section
namespace RowLP.Stability
open MultiView.Many MultiView.Gaussian MultiView.Information
open Finset hiding diag
open Matrix Real Filter Topology ProbabilityTheory MeasureTheory
noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]


/-! Use a rectangular subfamily of the transpositions. This gives
exactly one row and one column of possible dependencies for each test. -/

variable {I D : Type*} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {C : Joint V D} {R : Edge V → Matrix D D ℝ} {B : Finset V}
    {ρ η t h a b c L : ℝ} {l : ℕ}

def statisticGrid (C : Joint V D) (R : Edge V → Matrix D D ℝ)
    (P Q : Fin l → I) (B : Finset V) (b : ℝ) (i : Grid l) :=
  sample (Raw.generation I C) R (swapCoeff B (P i.1) (Q i.2)) b

theorem swap_tests (cross : Cross (Raw.generation I C) R)
    (cl : Close (Raw.generation I C) ρ) (hr : Radius V ρ η h)
    (minimizes : boundary (energies R) B = a)
    (hp : 0 < h) (hh : h ≤ 1/32) (hl : 0 ≤ L)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (scaled : b^2 * a = L)
    (P Q : Fin l → I) (p : Function.Injective P) (q : Function.Injective Q)
    (pq : ∀ i j, P i ≠ Q j) :
    ArrayTests (stdGaussian (EuclideanSpace ℝ (Input V I D)))
      (statisticGrid C R P Q B b) h L := by
  obtain ⟨hl',hv,hw,hu⟩ := slope_range hp hh
  constructor
  · intro i
    have single (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
        Laplace (stdGaussian (EuclideanSpace ℝ (Input V I D)))
          (statisticGrid C R P Q B b i) t 2 h L := by
      apply sparse_laplace cross cl hr (supported _ _ _) _ (by norm_num) (by norm_num)
        ht ht' hl hb hb' scaled
      rw [swap_cost _ _ (pq _ _),minimizes]
      ring
    exact ⟨sample_measurable cross _ _,single _ hl'.le (by linarith),
      single _ hv.le (by linarith),single _ hw.le hu.le⟩
  · intro i j ne shared
    let u := swapCoeff B (P i.1) (Q i.2)
    let v := swapCoeff B (P j.1) (Q j.2)
    have one : (P i.1 = P j.1 ∧ Q i.2 ≠ Q j.2) ∨ (P i.1 ≠ P j.1 ∧ Q i.2 = Q j.2) := by
      rcases shared with h1|h2
      · exact Or.inl ⟨congrArg P h1,fun e => ne (Prod.ext h1 (q e))⟩
      · exact Or.inr ⟨fun e => ne (Prod.ext (p e) h2),congrArg Q h2⟩
    have he : varianceCost (u+v) (energies R) = 2*5*a := by
      rw [shared_cost B (energies R) (pq _ _) (pq _ _) (pq _ _) (pq _ _) one,minimizes]
      ring
    have hf : (fun x => statisticGrid C R P Q B b i x + statisticGrid C R P Q B b j x)
        = sample (Raw.generation I C) R (u+v) b := by
      funext x
      simp only [statisticGrid,sample,statistic_add,mul_add,u,v]
    rw [hf]
    exact sparse_laplace cross cl hr (supported_pair _ _ _ _ _) he
      (by norm_num) (by norm_num) hv.le (by linarith) hl hb hb' scaled
  · intro i j h1 h2
    exact separate_pairs cross B b (p.ne h1) (pq _ _) (pq _ _).symm (q.ne h2)

theorem halves {n : ℕ} (hn : 2 ≤ n) :
    ∃ (l : ℕ) (P Q : Fin l → Fin n), 0 < l ∧ (n:ℝ) ≤ 3*(l:ℝ) ∧
      Function.Injective P ∧ Function.Injective Q ∧ ∀ i j, P i ≠ Q j := by
  refine ⟨n/2,fun i => ⟨i.val,by omega⟩,fun j => ⟨n/2+j.val,by omega⟩,
    by omega,?_,?_,?_,?_⟩
  · exact_mod_cast (show n ≤ 3*(n/2) by omega)
  · intro i j he
    exact Fin.ext (congrArg (@Fin.val n) he)
  · intro i j he
    exact Fin.ext (Nat.add_left_cancel (congrArg (@Fin.val n) he))
  · intro i j he
    have h : i.val = n/2+j.val := congrArg (@Fin.val n) he
    omega


end
end RowLP.Stability

