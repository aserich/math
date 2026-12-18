module
public import Bethe.InducedBall
public import Bethe.TreeBP

@[expose] public section
namespace Bethe.Model
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Graph Bethe.Tree Bethe.Tree.Ball
variable {G : Graph} (M : Model G) {v u : G.V} {r k R : ℕ} {a : Option ℕ}
  {F : ∀ T : Bethe.Tree, T.V → ℝ} {C : ℝ}

theorem rootedBall_ports (hu : G.close v k u) (hk : k < R) :
    (M.rootedBall v R).ports u = M.unroll.ports u := by
  refine filter_eq_self.mpr ?_
  intro i hi
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
  exact flagged_num.mpr (inner_ports hu hk z hz)

theorem ball_match {δ : ℝ} (hδ : 0 < δ) (hu : G.close v k u) (hk : k+r ≤ R) :
    Match (fun x y => |x-y| < δ) r
      (T:=M.rootedBall v R) (S:=M.unroll) u u a a := by
  induction r generalizing u k a with
  | zero =>
    change |M.b u - M.b u| < δ
    simpa using hδ
  | succ r ih =>
    have hp := M.rootedBall_ports hu (show k < R by omega)
    refine ⟨?_,Equiv.subtypeEquivRight (fun i => by rw [hp]),fun i => ⟨Iff.rfl,fun _ => ⟨?_,?_⟩⟩⟩
    · change |M.b u - M.b u| < δ
      simpa using hδ
    · change |M.portWeight i.val - M.portWeight i.val| < δ
      simpa using hδ
    have hi : i.val ∈ G.portSet u := (congrArg (fun s => i.val ∈ s) hp).mp i.property
    have he : G.adj u (G.stepTo u i.val) := by
      obtain ⟨z,hz,he⟩ := mem_image.mp hi
      rw [← he,G.stepTo_num,← mem_ports.mp hz]
      exact ⟨_,G.dart_link z⟩
    exact ih (a:=some (G.stepBack u i.val)) (hu.hop he) (by omega)

theorem ball_eval (v : G.V) (hF : BallTest r C F) :
    F (M.rootedBall v r) v = F M.unroll v := by
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  by_contra! h
  obtain ⟨δ,hδ,he⟩ := hF.cont _ _ _ h
  exact (lt_irrefl _ (he _ _ (M.ball_match hδ (.self 0) (zero_add r).le)))

/-- Test of the actual finite rooted ball. A test of trees is extended
by zero on cyclic inputs. In particular the constant-one test detects
loss of mass to cycles. -/
def ballTest (r : ℕ) (F : ∀ T : Bethe.Tree, T.V → ℝ) :=
  (∑ v : G.V, if G.Bad r v then 0 else F (M.rootedBall v r) v) / G.n

theorem ball_one (r : ℕ) : M.ballTest r (fun _ _ => 1) = 1 - G.badN r / G.n := by
  have he (v : G.V) : (if G.Bad r v then (0:ℝ) else 1) = 1 - (if G.Bad r v then 1 else 0) := by
    split <;> simp
  simp only [ballTest,he,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul,card_univ,mul_one]
  rw [sub_div,div_self G.n_pos.ne']
  rfl

theorem ball_error (hF : BallTest r C F) :
    |(∫ v, F M.unroll v ∂M.unroll.μ) - M.ballTest r F| ≤ (G.badN r / G.n) * C := by
  erw [M.unroll_integral (F M.unroll),ballTest,← sub_div,← sum_sub_distrib,abs_div,
    abs_of_pos G.n_pos,div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans ?_) G.n_pos.le
  change _ ≤ ((G.bad r).card : ℝ) * C
  rw [← nsmul_eq_mul,← sum_const,bad,sum_filter]
  refine sum_le_sum fun v _ => ?_
  split
  · rw [sub_zero]; exact hF.bound _ _
  rw [M.ball_eval v hF,sub_self,abs_zero]

end
end Bethe.Model
