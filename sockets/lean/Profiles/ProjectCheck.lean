module
public import Profiles.Sublist

@[expose] public section
namespace Profiles
open Real Finset Filter Topology
noncomputable section
open Sockets Selection
variable {X Y I J A B T U S Q : Type} {a b c d : ℝ} {k m n : ℕ}
variable [Fintype Q]

variable {f : Fin k → Fin n}

theorem restrict_joint (e : Function.Injective f) (p : Fin n → Selection.Dist Q) :
    (joint p).image (fun z => z ∘ f) = joint (p ∘ f) :=
  sample p ⟨f,e⟩

theorem restrict_H (e : Function.Injective f) {L : Rate (Config Q k)}
    (h : Regular L) (μ : Fin n → Trial Q) :
    H (pull L (fun z => z ∘ f)) μ = H L (μ ∘ f) := by
  have he (u) : edge (pull L (fun z => z ∘ f)) u = edge L (u ∘ f) := by
    rw [edge,gain_pull,restrict_joint e];rfl
  rw [H,funext he,H]
  exact tensor_sub (fun i => av_mean (μ i)) e (edge_ct h)

theorem restrict_test (e : Function.Injective f) (L : Rate (Config Q k))
    (p : Fin n → Selection.Dist Q) (j : Fin k) :
    testAt (pull L (fun z => z ∘ f)) p (f j) = testAt L (p ∘ f) j := by
  have he (w : Config Q k → ℝ) :
      slice (w ∘ fun z => z ∘ f) p (f j) = slice w (p ∘ f) j := by
    funext x
    rw [slice,slice,multi_eq,multi_eq,← update_key e,← restrict_joint e,Selection.Dist.image_E]
    rfl
  ext g
  exact congrArg L (funext fun w => congrArg g (he w))

theorem restrict_message (e : Function.Injective f) {L : Rate (Config Q k)}
    (h : Regular L) (μ : Fin n → Trial Q) (j : Fin k) :
    Same (message (pull L (fun z => z ∘ f)) μ (f j)) (message L (μ ∘ f) j) := by
  constructor
  intro F hF
  unfold message pool
  simp_rw [restrict_test e]
  have hv : Varies fun u => testAt L u j := testAt_var h j
  exact tensor_sub (fun i => av_mean (μ i)) e (hv.ct hF)

namespace Check

def inlaws (r : Check T Q b) (x : T → Trial Q) (i : Fin r.degree) := x (r.tag i)
def value (r : Check T Q b) (x : T → Trial Q) := H r.obs.rate (r.inlaws x)
def sent (r : Check T Q b) (x : T → Trial Q) := message r.obs.rate (r.inlaws x)
def deduction (r : Check T Q b) (x : T → Trial Q) :=
  ((r.degree:ℝ) - 1) * r.value x

theorem value_ct (r : Check T Q b) : Continuous r.value :=
  (H_ct r.ok.toRegular).comp (continuous_pi fun i => continuous_apply (r.tag i))

theorem sent_ok (r : Check T Q b) (x : T → Trial Q) (i) :
    Chan (r.sent x i) b := message_chan r.ok.toChan _ i

theorem sent_var (r : Check T Q b) (i) : Varies fun x => r.sent x i := by
  intro A _ e f he hf
  exact message_var r.ok.toRegular i (a := r.inlaws ∘ e)
    ((continuous_pi fun j => continuous_apply (r.tag j)).comp he) hf

end Check

end
end Profiles

