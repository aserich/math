module
public import Sockets.Smoothing

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S T Q Y : Type} [Fintype S] [Fintype T] {k d m n : ℕ} {a b c h A B t δ ε η : ℝ}
  {L K U V : Rate S} {D E : Fin k → Rate S} {u : Fin k → ℝ}

def trueCost (L : Rate S) (x : S) := givenAt L x fun v => log (v x)

def informationGiven (p : Dist S) (L : Rate S) :=
  p.E fun x => givenAt L x fun v => log (v x) - log (p.E v)

theorem trueCost_atom (l : Chan L a) (x : S) :
    trueCost L x = gain L (atom x) := by
  rw [← l.planted_log]
  simp only [planted,evidence,Dist.atom_E]
  rfl

theorem trueCost_bound (l : Chan L b) {C : ℝ} (h : ∀ z ∈ Set.Icc 0 b, phi z ≤ C)
    (x : S) : |trueCost L x| ≤ C := by
  rw [trueCost_atom l,abs_of_nonneg (l.gain_nn _)]
  exact l.gain_le h _

theorem information_identity (l : Block L a) (p : Dist S) :
    informationGiven p L = p.E (trueCost L) - gain L p := by
  rw [← l.avg_log,← Dist.sub]
  exact p.eq fun x => (l.given x).sub (fun v => log (v x)) (evidence p)

omit [Fintype S] in
theorem trueCost_times (l : Block L a) (r : Block K b) (x : S) :
    trueCost (L ⋆ₛ K) x = trueCost L x + trueCost K x := by
  unfold trueCost
  rw [given_times r]
  have he : givenAt L x (fun u => givenAt K x fun v => log ((u*v) x)) =
      givenAt L x (fun u => givenAt K x fun v => log (u x) + log (v x)) := by
    refine l.eq fun u _ => ?_
    by_cases h : u x = 0
    · simp [h]
    refine congrArg (u x * ·) (r.eq fun v _ => ?_)
    by_cases e : v x = 0
    · simp [e]
    simp only [Pi.mul_apply,log_mul h e]
  rw [he]
  simp only [(r.given x).add,(r.given x).const,(l.given x).add,(l.given x).const]

omit [Fintype S] [Fintype T] in
theorem trueCost_pull (L : Rate S) (v : T → S) (x : T) :
    trueCost (pull L v) x = trueCost L (v x) := rfl

omit [Fintype S] in
theorem trueCost_stack (ha : 1 ≤ a) (l : ∀ i, Block (D i) a) (x : S) :
    trueCost (stack D) x = ∑ i, trueCost (D i) x := by
  induction k with
  | zero => simp [trueCost,givenAt,skipObs,point]
  | succ k ih =>
    have ht (i : Fin k) : Block (Fin.tail D i) a := l i.succ
    rw [stack_next,trueCost_times (l 0) (stack_block ha ht),ih ht,Fin.sum_univ_succ]
    rfl

end
end Sockets

