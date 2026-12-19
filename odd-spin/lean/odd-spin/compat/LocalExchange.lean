-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import LocalGains

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]


namespace Bulk

open Fusion Cavity
attribute [local instance] carrierMeasurable carrierBorel

variable {p N L : ℕ} [NeZero N] {F : Table κ p} {B : ℝ}

def newGain (d : ℝ≥0) (F : Table κ p) (D : Decor L N) (j : Fin (p+1)) (v : control L p) :=
  averageGain D F (reservoirRate d p N) (intensity p d) (Cavity.fresh F j v)

def oldGain (d : ℝ≥0) (F : Table κ p) (D : Decor L N) (j : Fin (p+1)) (v : control L p) :=
  averageGain D F (reservoirRate d p N) (intensity p d) (veteran F j v)

def probed (D : Decor L N) (F : Table κ p) (v : control L p) (d : ℝ≥0) (i : Fin N) :=
  ∫ E, probeAt D F v i E ∂distribution N F (d*N)

lemma conditional_exchange (hb : 0 ≤ B) (hf : ∀ e s, |F e s| ≤ B)
    (hs : Symmetric F) (d : ℝ≥0) (D : Decor L N) (j : Fin (p+1)) (v : control L p) :
    |(probed D.lift F v d 0 - FiniteLaw.uniform.expect (fun i : Fin N => probed D.lift F v d i.succ)) -
      (newGain d F D j v - oldGain d F D j v)| ≤ 2*newError B d p N := by
  have h₁ := new_approx hb hf hs j d (probe_lip D.lift F v 0)
  have h₂ := new_approx hb hf hs j d (common_lip D.lift F v)
  unfold commonAt at h₂
  rw [FiniteLaw.integral_expect _ _ (fun E (i : Fin N) => probeAt D.lift F v i.succ E)
    (fun i => integrable_lipschitz_of_id _ (dist_first _ _ _) (probe_lip _ _ _ _))] at h₂
  rw [newGain,oldGain,average_new D F j _ _ (probe_lip D.lift F v 0) _ (fun E => fresh_value D E F j v),
    average_new D F j _ _ (common_lip D.lift F v) _ (fun E => old_value D E F j v)]
  unfold probed commonAt
  rw [abs_le]
  constructor <;> linarith [abs_le.mp h₁,abs_le.mp h₂]

end Bulk

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
