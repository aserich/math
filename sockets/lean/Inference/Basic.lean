module
public import Sockets.Truth
public import Sockets.Entropy

@[expose] public section
namespace Inference
open Real Finset Filter Topology
noncomputable section

abbrev Prob (X : Type) [Fintype X] := Selection.Dist X

open Sockets Selection MeasureTheory
variable {S T Q Y A R : Type} [Fintype S] [Fintype Q] [Fintype T]
  {a b d c t s ε δ : ℝ} {k n m : ℕ}
  {p q : Prob S} {μ ν : Trial S} {L K U V : Rate S}

/-- Information of an experiment, in nats. Defined by averaging
    likelihood scores to include continuous mixtures of finite tests. -/
def info (p : Prob S) (L : Rate S) := known p L - gain L p

theorem info_entropy (l : Chan L a) (p : Prob S) :
    info p L = entropy p - remaining p L := by
  rw [l.site_entropy,info]
  ring

theorem known_eq (l : Chan L a) (p : Prob S) : known p L = p.E (trueCost L) := by
  rw [known_atoms]
  exact p.eq fun x => (trueCost_atom l x).symm
theorem finite_info (l : Block L a) (p : Prob S) :
    info p L = informationGiven p L := by rw [info,known_eq l.toChan,information_identity l]

theorem info_skip (p : Prob S) : info p skipObs = 0 := by
  rw [info,known_skip,gain_skip,sub_zero]

theorem info_ct (l : Chan L a) : Continuous (fun p => info p L) := by
  simp only [info,known_eq l]
  exact (show Continuous (fun p : Prob S => p.E (trueCost L)) from
    Selection.Dist.continuous_E continuous_id (fun _ => continuous_const)).fun_sub l.gain_ct

theorem bary_known (h : Bary p μ) (L : Rate S) :
    av μ (fun q => known q L) = known p L := by
  simp only [known_atoms]
  exact h.linear _

theorem av_info (h : Bary p μ) (l : Chan L a) :
    av μ (fun q => info q L) = known p L - av μ (gain L) := by
  have hc : Continuous (fun q => known q L) := by
    simp only [known_eq l]
    exact Selection.Dist.continuous_E continuous_id (fun _ => continuous_const)
  rw [← bary_known h,← av_sub μ hc l.gain_ct]
  rfl

theorem jensen_atoms {f : Prob S → ℝ} (p : Prob S) (hf : CTest f) :
    f p ≤ p.E (fun x => f (atom x)) := by
  classical
  have hb : Bary p (lawOf p (draw p atom)) := by
    intro x
    rw [mixture_eq p p atom (Selection.Dist.continuous_apply x)]
    simp [Selection.Dist.E,atom_apply,mul_ite]
  rw [← mixture_eq p p atom hf.ct]
  exact bary_jensen hb hf

theorem data_processing (l : Chan L a) (r : Chan K b) (h : Finer L K) (p : Prob S) :
    info p L ≤ info p K := by
  have he := jensen_atoms p (h.diff_convex l.toRegular r.toRegular)
  rw [p.sub] at he
  rw [info,info,known_atoms,known_atoms]
  linarith

theorem info_nn (l : Chan L a) (p : Prob S) : 0 ≤ info p L := by
  rw [← info_skip p]
  exact data_processing (skip_chan l.ge) l l.base _

theorem condition_detail (l : Chan L a) (r : Chan K b) (h : Finer L K) (hp : Bary p μ) :
    av μ (fun q => info q K) - av μ (fun q => info q L) ≤ info p K - info p L := by
  rw [av_info hp l,av_info hp r,info,info]
  linarith [bary_jensen hp (h.diff_convex l.toRegular r.toRegular) |>.trans_eq
    (av_sub μ r.gain_ct l.gain_ct)]

theorem info_chain (l : Chan L a) (r : Chan K b) (p : Prob S) :
    info p (L ⋆ₛ K) = info p L + av (out p L) (fun q => info q K) := by
  rw [av_info (l.bary p) r,info,info,known_both l r,l.chain r]
  ring

theorem info_flip (l : Chan L a) (r : Chan K b) (p : Prob S) :
    info p (L ⋆ₛ K) = info p (K ⋆ₛ L) := by
  rw [info,info,known_both l r,known_both r l,add_comm,same_gain (l.flip r)]

theorem information_pull (L : Rate T) (g : S → T) (p : Prob S) :
    info p (pull L g) = info (p.image g) L := by
  rw [info,info,gain_pull,known,known,Selection.Dist.image_E]
  rfl

end
end Inference

