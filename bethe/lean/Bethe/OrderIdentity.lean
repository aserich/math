module
public import Bethe.RestoreBonus

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Labels
variable {T S : Tree} {D E : Scope} {r s k d i j n : ℕ} {a c W ε : ℝ} {x y : T.V × Ω}

/-- Finite scores in the local order variational problem. The
remaining rules have an infinite expected relative-entropy loss. -/
def ruleValues (T : Tree) (c : ℝ) : Set ℝ :=
  {z | ∃ F : T.Decision, F.Local ∧ F.finiteScore ∧ z = F.value c}

theorem order_approx (hc : 0 < c) (hW : T.Bounded W) (he : 0 < ε) :
    ∃ F : T.Decision, F.Local ∧ F.finiteScore ∧ T.bethe c ≤ F.value c + ε := by
  have he' : 0 < ε/3 := by positivity
  have ht := T.affected_limit.const_mul (log (1+c))
  rw [mul_zero] at ht
  obtain ⟨d,h₁,h₂⟩ := (((bethe_cut hc hW).eventually
    (lt_mem_nhds (show T.bethe c-ε/3 < T.bethe c by linarith))).and
      (ht.eventually (gt_mem_nhds he'))).exists
  obtain ⟨B,k,a,ha,_,hb⟩ := plan_lower hc (T.cut_bounded hW d) (T.cut_cap d) he'
  let F := B.use (T.cut d) ha
  have hf : F.finiteScore := B.use_int ha (T.cut_bounded hW d) (T.cut_cap d)
  have hg := F.restore_finite hf
  refine ⟨F.restore,⟨B.r+1,F.restore_reads (B.use_reads _ ha)⟩,hg,?_⟩
  linarith! only [h₁,h₂,hb,F.restore_short hc hW hf k,
    F.restore.short_value hc hW hg k]

/-- Theorem 2. Arbitrary degrees, no moment assumption. -/
theorem order_lub (hc : 0 < c) (hW : T.Bounded W) :
    IsLUB (T.ruleValues c) (T.bethe c) := by
  constructor
  · rintro _ ⟨F,h,hf,rfl⟩
    exact h.upper hc hW hf
  intro b hb
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨F,hl,hf,h⟩ := order_approx hc hW he
  exact h.trans (add_le_add (hb ⟨F,hl,hf,rfl⟩) le_rfl)

theorem direct_tree_identity (hc : 0 < c) (hW : T.Bounded W) :
    sSup (T.ruleValues c) = T.bethe c := by
  obtain ⟨F,hl,hf,_⟩ := order_approx hc hW one_pos
  exact (order_lub hc hW).csSup_eq ⟨_,F,hl,hf,rfl⟩

theorem percolate_local (T : Tree) (hc : 0 < c) : (T.percolate hc).Local := by
  refine ⟨0,fun u => theta c u.weight,?_,fun u => theta_unit hc (T.hw _ _),fun _ _ => rfl⟩
  exact (Question.mweight _ _).div (measurable_const.add (Question.mweight _ _))

theorem bethe_of_percolation (hc : 0 < c) (hW : T.Bounded W) (hf : T.FiniteMean)
    (hb : ∀ v, T.b v = 0) (hs : 0 < T.percolation hc) :
    T.B₀ c < T.bethe c :=
  (T.percolation_strict hc hW hf hb hs).trans_le
    ((T.percolate_local hc).upper hc hW (T.theta_finite hc hW hf))

/-- Corollary 9. The equivalence for 1 < q < 2 (c = q-1). -/
theorem percolation_test (hc : 0 < c) (h1 : c < 1) (hW : T.Bounded W) (hf : T.FiniteMean)
    (hb : ∀ v, T.b v = 0) : T.bethe c = T.B₀ c ↔ T.percolation hc = 0 := by
  refine ⟨fun h => ?_,bethe_of_extinction hc h1 hW hf hb⟩
  have hh : 0 ≤ T.percolation hc := measureReal_nonneg
  exact le_antisymm (le_of_not_gt fun hs => (bethe_of_percolation hc hW hf hb hs).ne h.symm) hh

end
end Bethe.Tree
