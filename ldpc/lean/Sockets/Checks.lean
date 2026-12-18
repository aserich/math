module
public import Sockets.RandomLift

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S T Q Y : Type} {k d m n : ℕ} {a b : ℝ} {D : Fin k → Rate S} {L K : Rate S}

def Blind (L : Rate S) :=
  ∀ f g, (∀ a, f (fun _ => a) = g (fun _ => a)) → L f = L g

theorem Blind.skip : Blind (skipObs (S := S)) := fun _ _ h => h 1
theorem Blind.read (h : Blind L) (v : T → S) : Blind (pull L v) :=
  fun _ _ he => h _ _ he

theorem Blind.both (h : Blind L) (r : Blind K) : Blind (L ⋆ₛ K) :=
  fun _ _ he => h _ _ fun a => r _ _ fun b => he (a*b)

theorem Blind.all (h : ∀ i, Blind (D i)) : Blind (stack D) := by
  induction k with
  | zero => rw [stack_nil]; exact .skip
  | succ k ih =>
    rw [stack_next]
    exact (h 0).both (ih (D := Fin.tail D) (fun i => h i.succ))

theorem Blind.drawn [Fintype T] (p : Dist T) (u : T → ℝ) :
    Blind (draw p (fun y (_ : S) => u y)) :=
  fun _ _ h => p.eq fun y => h (u y)

theorem Blind.information [Fintype S] (h : Blind L) (l : Block L a) (p : Dist S) :
    informationGiven p L = 0 := by
  rw [information_identity l,funext (trueCost_atom l.toChan),← known_atoms,sub_eq_zero]
  refine Eq.trans (p.eq (g := fun _ => gain L p) (fun i => h _ _ ?_)) (p.const _)
  intro x
  simp [ridge]

variable [Fintype Q] [DecidableEq Y] {P : Profile Q Y d m k}

theorem Profile.Good.no_data (l : P.Good b) (h : ∀ a, Blind (P.obs a)) (r : ∀ i, Blind (P.fac i))
    (n : ℕ) [NeZero n] : P.posteriorEntropy n = P.priorEntropy := by
  have hx : Blind P.model.localObs :=
    Blind.all (D := fun i => pull (P.obs i) (fun z : Config Q d => z i)) fun i => (h i).read _
  have hy : Blind P.model.factor := Blind.all r
  have hz (e : Design n P.tag) : Blind (network P.model (full Q k n) e) :=
    (Blind.all (D := observed P.model) (fun i => hx.read _)).both
      (Blind.all (D := atRow P.model (full Q k n) e) (fun i => hy.read _))
  have hi (e : Design n P.tag) := (hz e).information
    (l.ready.net (legal_full l.ready.ge) e) (iid P.model.prior n)
  rw [l.posterior_eq]
  simp only [Profile.information,mutualInfo,hi,Dist.const,zero_div,sub_zero]

namespace Statement.Typed

/-- At every finite size, if outputs depend only on the observation type,
    the entropy per variable is exactly the prior entropy per variable. -/
theorem no_information {A R : Type} [Fintype A] [Fintype R] [Nonempty A] [Nonempty R]
    (p : Fin d → Prob Q) (v : Fin k → Fin d) (w : Fin k → Fin m) (tag : Fin k → Y)
    (U : Fin d → Prob A) (K : Fin m → Prob R) (n : ℕ) [NeZero n] :
    posterior p v tag (fun i => experiment (fun _ => U i)) (fun r => experiment (fun _ => K r)) n =
      (∑ i, shannon (p i)) / d := by
  let x := fun i y => (Fintype.card A:ℝ) * U i y
  let y := fun r j => (Fintype.card R:ℝ) * K r j
  obtain ⟨_,h⟩ := Profile.finite p v w tag
    (α := fun _ => Dist.uniform A) (ρ := fun _ => Dist.uniform R)
    (L := fun i a _ => x i a) (W := fun r j _ => y r j)
    (fun i a _ => mul_nonneg (by positivity) ((U i).2.1 a))
    (fun i z => normalized (fun _ : Q => U i) z)
    (fun r j _ => mul_nonneg (by positivity) ((K r).2.1 j))
    (fun r z => normalized (fun _ : Config Q k => K r) z) (fun _ _ _ _ _ => rfl)
  unfold posterior allOf
  simp only [product_eq_tensor]
  exact h.no_data (fun i => Blind.drawn _ (x i)) (fun r => Blind.drawn _ (y r)) n

end Statement.Typed

end
end Sockets

