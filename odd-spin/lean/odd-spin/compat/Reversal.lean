-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Action

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]


namespace Fusion

open PartOneProof.Kernel

variable {p L : ℕ}

lemma initial_score (m : Fin (L+1) → ℝ) (hp : ∀ i, 0 < m i) (hl : m (Fin.last L) = 1)
    (x : Block (L+1)) :
    backwardLog _ (act (zeroPoint L) x).T m (act (zeroPoint L) x).H = score m x := by
  induction L with
  | zero =>
    have h : m 0 = 1 := hl
    change (FiniteLaw.uniform.bind (fun _ : Spin => x.T.1)).logMean (m 0)
      (fun z => 0 + x.A (z.2,()) z.1) = x.T.1.logMean (m 0)
        (fun a => leafLog (x.A (a,())))
    simp only [h,FiniteLaw.logMean,FiniteLaw.expMoment,one_mul,zero_add,div_one,FiniteLaw.expect_bind]
    rw [FiniteLaw.expect_comm]
    congr 1
    apply FiniteLaw.expect_congr
    intro a
    rw [coin_mean,leafLog,Real.exp_log (by positivity)]
    unfold coinMean; rw [FiniteLaw.expect_uniform]; simp [Spin]
  | succ L ih =>
    let f := fun z : Spin × x.α =>
      backwardLog _ (act (zeroPoint L) (child x z.2)).T (tail m) (act (zeroPoint L) (child x z.2)).H
    change (FiniteLaw.uniform.bind (fun _ : Spin => x.T.1)).logMean (m 0) f = _
    have he (z : Spin × x.α) : f z = energy m x z.2 :=
      ih (tail m) (fun i => hp _) hl (child x z.2)
    rw [funext he,score_step]
    simp only [FiniteLaw.logMean,FiniteLaw.expMoment,FiniteLaw.expect_bind,FiniteLaw.expect_const]

omit [Fintype κ] [Nonempty κ] in
lemma bundle_score (F : Table κ p) (xs : List (Message κ L p)) :
    score (gridExponents L) (bundle F xs) = star F xs :=
  (initial_score _ (gridExponents_pos L) (gridExponents_last L) _).symm.trans (act_bundle _ _ _)

def Reversible (F : Table κ p) : Prop :=
  ∃ π : Fin (p+1) → Equiv.Perm κ, ∀ (L : ℕ) (v : control L p) (e : κ) (s : Spin) y,
    pay v (F (π v.1 e)) s y = pay v (F e) (!s) y

def flipSign {F : Table κ p} (hr : Reversible F) (a : Message κ L p) : Message κ L p :=
  (a.1,hr.choose a.1.1 a.2)

omit [Fintype κ] [Nonempty κ] in
lemma bundle_reverse {F : Table κ p} (hr : Reversible F) (xs : List (Message κ L p)) :
    bundle F (xs.map (flipSign hr)) = rev (bundle F xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have h : atom F (flipSign hr a) = rev (atom F a) := by
      unfold atom rev flipSign
      congr 1
      funext y s
      exact hr.choose_spec _ _ _ _ _
    rw [List.map_cons,bundle,bundle,ih,h]; rfl

omit [Fintype κ] [Nonempty κ] in
lemma stack_append (F : Table κ p) (xs ys : List (Message κ L p)) (S : Point L) :
    stack F S (xs ++ ys) = stack F (stack F S xs) ys := by
  induction xs generalizing S with
  | nil => rfl
  | cons a xs ih => exact ih (feed S F a)

omit [Fintype κ] [Nonempty κ] in
lemma act_suffix (F : Table κ p) (xs ys : List (Message κ L p)) (S : Point L) :
    value (stack F (act S (bundle F xs)) ys) = value (stack F S (xs ++ ys)) := by
  induction xs generalizing S with
  | nil =>
    have h : goesTo (act S (nilBlock _)) S := by
      refine ⟨Prod.fst,projects_first _ S.T (nilBlock (L+1)).T,?_⟩
      intro w
      dsimp only [act,nilBlock]
      erw [add_zero,pathMap_fst]
      exact ⟨rfl,rfl⟩
    exact (h.stack_same F ys).same
  | cons a xs ih =>
    rw [bundle,← ((act_assoc _ _ _).stack_same _ _).same]
    exact ih (feed S F a)

omit [Fintype κ] [Nonempty κ] in
lemma joined {F : Table κ p} (hr : Reversible F) (xs ys : List (Message κ L p)) :
    gap (gridExponents L) (bundle F xs) (bundle F ys) =
      star F xs + star F ys - star F (xs ++ ys.map (flipSign hr)) := by
  rw [gap,bundle_score,bundle_score,← bundle_reverse hr,
      ← initial_score _ (gridExponents_pos L) (gridExponents_last L)]
  change _ - value (act _ _) = _
  rw [← (act_assoc _ _ _).same,act_bundle]
  rw [act_suffix]; rfl

end Fusion

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
