module

public import MultiView.ManyLimit

@[expose] public section

/-! Equivariance of the LP, including the local partition constraints. -/

namespace MultiView.Many
open Finset Matrix MultiView.Gaussian
noncomputable section

variable {V I D : Type*} [Fintype V] [LinearOrder V] [Fintype I] [DecidableEq I]

abbrev Orders (V I : Type*) := V → Equiv.Perm I

def reindex (σ : Orders V I) : Equiv.Perm (Tuple V I) where
  toFun := fun e v => σ v (e v)
  invFun := fun e v => (σ v).symm (e v)
  left_inv := fun e => by funext v; simp
  right_inv := fun e => by funext v; simp

def plan (σ : Orders V I) (z : Tuple V I → ℝ) : Tuple V I → ℝ := fun e => z (reindex σ e)

def inverse (σ : Orders V I) : Orders V I := fun v => (σ v).symm

variable (σ : Orders V I)

omit [Fintype V] [LinearOrder V] [Fintype I] [DecidableEq I] in
theorem plan_inverse (z : Tuple V I → ℝ) : plan σ (plan (inverse σ) z) = z := by
  funext e
  unfold plan
  exact congrArg z ((reindex σ).symm_apply_apply e)

omit [LinearOrder V] [Fintype I] in
theorem agreement_inv (y e : Tuple V I) :
    agreement (reindex σ y) (reindex σ e) = agreement y e := by
  ext v
  simp [reindex]

theorem feasible {z : Tuple V I → ℝ} (hz : Feasible z) : Feasible (plan σ z) := by
  refine ⟨fun e => hz.nonneg _, ?_, ?_⟩
  · intro a i
    have h := hz.rows a (σ a i)
    rw [← Equiv.sum_comp (reindex σ)] at h
    simpa [plan, reindex] using h
  · intro y
    obtain ⟨π, hp⟩ := hz.mixtures (reindex σ y)
    refine ⟨π, hp.nonneg, hp.total, hp.valid, ?_⟩
    intro B hb
    rw [← hp.blocks B hb]
    conv_rhs => rw [← Equiv.sum_comp (reindex σ)]
    simp only [agreement_inv, plan]

omit [DecidableEq I] in
theorem value_inv (w z : Tuple V I → ℝ) :
    value (plan σ w) (plan σ z) = value w z :=
  Equiv.sum_comp (reindex σ) (fun e => z e * w e)

def WinsFor (a : V) (σ : Orders V I) (w : Tuple V I → ℝ) : Prop :=
  Feasible (plan σ (truth a)) ∧
    ∀ z, Feasible z → z ≠ plan σ (truth a) → value w z < value w (plan σ (truth a))

theorem perturbed {a : V} {W : Tables V I} {η : ℝ} (h : Stable a W η)
    (w : Tuple V I → ℝ) (hh : ∀ e, |w e - weight W (reindex σ e)| ≤ η) :
    WinsFor a σ w := by
  refine ⟨feasible σ (truth_feasible a), ?_⟩
  intro z hz hne
  have hinv : plan (inverse σ) z ≠ truth a := by
    intro he
    exact hne ((plan_inverse σ z).symm.trans (congrArg (plan σ) he))
  have he : ∀ e, |plan (inverse σ) w e - weight W e| ≤ η := by
    intro e
    have hv := hh ((reindex σ).symm e)
    rw [Equiv.apply_symm_apply] at hv
    exact hv
  have hs := h _ he _ (feasible (inverse σ) hz) hinv
  rw [← value_inv σ _ (plan (inverse σ) z), ← value_inv σ _ (truth a),
    plan_inverse, plan_inverse] at hs
  exact hs

def display (σ : Orders V I) (Y : Coord V I D → ℝ) : Coord V I D → ℝ :=
  fun x => Y ((x.1.1, σ x.1.1 x.1.2),x.2)

variable [Fintype D]

/-- Observable objective coefficients. -/
def costs (R : Edge V → Matrix D D ℝ) (Y : Coord V I D → ℝ) :=
  weight (transformed (pairValue R Y) (fun p => frob (R p)))

omit [Fintype I] [DecidableEq I] in
theorem displayed (R : Edge V → Matrix D D ℝ) (Y : Coord V I D → ℝ) (e : Tuple V I) :
    costs R (display σ Y) e = costs R Y (reindex σ e) := rfl

end
end MultiView.Many
