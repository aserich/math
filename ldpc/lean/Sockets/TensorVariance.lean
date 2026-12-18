module
public import Sockets.Mask

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S : Type} [Fintype S] {n k m j l : ℕ} {a b d t c C : ℝ} {p : Dist S}
  {L K M : Rate (Config S n)} {R : Rate S}

def outside (i : Fin n) (x y : Config S n) := ∀ j, j ≠ i → x j = y j

/-- Efron-Stein with arbitrary deletion estimators. -/
theorem iid_delete (p : Dist S) (f : Config S n → ℝ) (g : Fin n → Config S n → ℝ)
    (h : ∀ i x y, outside i x y → g i x = g i y) :
    spread (iid p n).E f ≤ ∑ i, (iid p n).E (fun x => (f x - g i x)^2) := by
  induction n with
  | zero => simp [spread,iid_zero]
  | succ n ih =>
    let F (z : S) (x : Config S n) := f (Fin.cons z x)
    have he (z : S) (i : Fin n) (x y : Config S n) (ho : outside i x y) :
        g i.succ (Fin.cons z x) = g i.succ (Fin.cons z y) := by
      apply h
      intro j hj
      cases j using Fin.cases with
      | zero => simp
      | succ j =>
        simp only [Fin.cons_succ]
        exact ho j fun e => hj (congrArg Fin.succ e)
    have hh := p.mono (f := fun z => spread (iid p n).E (F z))
      (fun z => ih (F z) (fun i x => g i.succ (Fin.cons z x)) (he z))
    rw [p.sum] at hh
    obtain ⟨z⟩ : Nonempty S := by
      by_contra! h
      have ht := p.one
      simp at ht
    have hu (x : Config S n) : spread p.E (fun y => F y x) ≤
        p.E (fun y => (F y x - g 0 (Fin.cons y x))^2) := by
      refine ((atoms p).spread_le _ (g 0 (Fin.cons z x))).trans (p.mono fun y => le_of_eq ?_)
      have hv : g 0 (Fin.cons z x) = g 0 (Fin.cons y x) := by
        apply h
        intro j hj
        cases j using Fin.cases <;> simp_all only [ne_eq,not_true_eq_false,Fin.cons_succ]
      rw [hv]
    have ht := (iid p n).mono hu
    rw [Dist.swap] at ht
    rw [spread,iid_succ,iid_succ,Fin.sum_univ_succ,add_comm ((iid p (n+1)).E _)]
    simp only [iid_succ]
    exact ((atoms p).tensorize (atoms (iid p n)) F).trans (add_le_add hh ht)

theorem cond_spread (h : ∀ i : Fin n, Mask (outside i) L C) (p : Dist S) :
    spread (iid p n).E (condLog L (iid p n)) ≤ n*C^2 := by
  choose K d v r w using h
  have hu := iid_delete p (condLog L (iid p n)) (fun i => condLog (K i) (iid p n))
    (fun i x y hx => congrFun (w i x y hx) _)
  exact hu.trans ((sum_le_sum (s := univ) (fun i _ => (r i).sq (iid p n))).trans_eq
    (by simp))

theorem Block.variance (r : Block L a) (h : Noise L c)
    (v : ∀ i : Fin n, Mask (outside i) L C) (p : Dist S) :
    spread (planted (iid p n) L) (evidence (iid p n)) ≤ c + n*C^2 := by
  have hs := cond_spread v p
  have he := h (iid p n)
  rw [spread,r.condition,r.condition]
  unfold spread at hs he
  rw [Dist.sub] at he
  unfold condLog at hs
  linarith

theorem Block.log_deviation (r : Block R a) (p : Dist S) (h : spread (planted p R) (evidence p) ≤ C) :
    planted p R (fun x => |evidence p x - gain R p|) ≤ √C := by
  refine Real.le_sqrt_of_sq_le (((r.plant p).jensen _).trans ?_)
  rw [← r.planted_log p]
  simp only [sq_abs,(r.plant p).centered]
  exact h
end
end Sockets

