module
public import Profiles.Coding

@[expose] public section
namespace Profiles
open Real Finset Filter Topology
noncomputable section
open Sockets Selection
variable {X Y I J A B T U S Q : Type} {a b c d : ℝ} {k m n : ℕ}
variable {Z : Type} {L : Filter Z} {w v : I → ℝ} {μ ν : Z → I → ℝ}

variable [Fintype Q] {C : I → Rate Q}

def channelLaw (b : ℝ) (w : I → ℝ) (C : I → Rate Q) :=
  blend w (fun i => Code.law b (C i))

def channel (b : ℝ) (w : I → ℝ) (C : I → Rate Q) :=
  push (av (channelLaw b w C)) (Code.read b)

namespace Mix
theorem channel_formula (h : Mix w) (g : ∀ i, Chan (C i) b)
    {F : (Q → ℝ) → ℝ} (hf : Continuous F) :
    HasSum (fun i => w i * C i F) (channel b w C F) := by
  have he := h.formula (fun i => Code.law b (C i)) (hf.comp (Code.read_ct (b := b)))
  simp only [Function.comp_def] at he
  have he' (i) : av (Code.law b (C i)) (fun p => F (Code.read b p)) = C i F :=
    Code.reconstruct (g i) hf
  simp_rw [he'] at he
  exact he

theorem channel_ok (h : Mix w) (hb : 1 ≤ b) (g : ∀ i, Chan (C i) b) :
    Chan (channel b w C) b := by
  refine ⟨⟨(av_reg _).push_map Code.read_ct,hb,?_⟩,?_,?_⟩
  · intro f hf hp
    rw [← (h.channel_formula g hf).tsum_eq]
    exact tsum_nonneg fun i => mul_nonneg (h.nn i) ((g i).supp hf hp)
  · have he := h.channel_formula g (continuous_const (y := (1:ℝ)))
    have hw (i) : C i (fun _ => 1) = 1 := (g i).unit
    simp_rw [hw,mul_one] at he
    exact he.unique h.prob
  · intro j
    have he := h.channel_formula g (continuous_apply j)
    simp_rw [fun i => (g i).coord j,mul_one] at he
    exact he.unique h.prob

theorem channel_ct [TopologicalSpace Z] {G : Z → I → Rate Q}
    (h : ∀ z, Mix (μ z)) (hw : ∀ i, Continuous fun z => μ z i)
    (g : ∀ z i, Chan (G z i) b) (r : ∀ i, Varies fun z => G z i) :
    Varies fun z => channel b (μ z) (G z) := by
  have ht : Continuous fun z => channelLaw b (μ z) (G z) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    exact (h z).limit h (fun i => (hw i).continuousAt)
      (fun i => (Code.varies (G := fun z => G z i) (fun z => g z i) (r i)).continuousAt)
  intro A _ e f he hf
  exact av_vary (ht.comp he)
    (f := fun z p => f z (Code.read b p))
    (hf.comp (continuous_fst.prodMk (Code.read_ct.comp continuous_snd)))

end Mix

end
end Profiles

