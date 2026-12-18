module
public import Sockets.Statement

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S T X : Type} [Fintype S] [Fintype T] {k d m : ℕ} {a b c h A B : ℝ}
  {L K M P : Rate S} {D E : Fin k → Rate S} {u : Fin k → ℝ} {i j : Fin k}

/-- Two experiments agree in posterior law at every prior. Their output
    divergences from their respective references may differ by a constant. -/
structure Offset (L K : Rate S) (c : ℝ) : Prop where
  pay : ∀ p : Dist S, gain L p = gain K p + c
  law : ∀ p : Dist S, out p L = out p K

theorem skip_out (p : Dist S) : out p skipObs = pureLaw p := by
  apply av_ext
  intro f hf
  rw [av_pure,(skip_chan (b := 1) le_rfl).out_test p hf]
  simp [skipObs,point]

namespace Offset

theorem refl (L : Rate S) : Offset L L 0 :=
  ⟨fun _ => (add_zero _).symm,fun _ => rfl⟩

theorem scalar {R : Rate T} (r : Block R b) (p : Dist T) :
    Offset (shrink R (fun _ : S => p)) skipObs (gain R p) :=
  ⟨fun q => by rw [gain_shrink,gain_skip,zero_add],fun q => by rw [out_scalar r,skip_out]⟩

theorem times (u : Offset L K c) (v : Offset M P h)
    (l : Chan L a) (r : Chan K b) (s : Chan M A) (t : Chan P B) :
    Offset (L ⋆ₛ M) (K ⋆ₛ P) (c+h) := by
  constructor
  · intro p
    rw [l.chain s,r.chain t,u.pay,u.law,funext v.pay,av_add _ t.gain_ct continuous_const,av_const]
    ring
  intro p
  apply av_ext
  intro f hf
  rw [l.tower s _ hf,r.tower t _ hf,u.law]
  exact congrArg (av _) (funext fun q => by rw [v.law])

theorem series (hd : ∀ i, Offset (D i) (E i) (u i))
    (ha : 1 ≤ a) (hb : 1 ≤ b) (l : ∀ i, Chan (D i) a) (r : ∀ i, Chan (E i) b) :
    Offset (stack D) (stack E) (∑ i, u i) := by
  induction k with
  | zero => rw [stack_nil,stack_nil,Fintype.sum_empty];exact refl _
  | succ k ih =>
    rw [stack_next,stack_next,Fin.sum_univ_succ]
    have ht (i : Fin k) : Chan (Fin.tail D i) a := l i.succ
    have hu (i : Fin k) : Chan (Fin.tail E i) b := r i.succ
    exact (hd 0).times (ih (u := Fin.tail u) (fun i => hd i.succ) ht hu)
      (l 0) (r 0) (stack_chan ha ht) (stack_chan hb hu)

theorem skip (hd : ∀ i, Offset (D i) (E i) (u i))
    (ha : 1 ≤ a) (hb : 1 ≤ b) (l : ∀ i, Chan (D i) a) (r : ∀ i, Chan (E i) b)
    (j : Fin k) :
    Offset (stack (omitAt D j)) (stack (omitAt E j)) (∑ i, Function.update u j 0 i) := by
  refine series ?_ ha hb (omit_chan ha l j) (omit_chan hb r j)
  intro i
  by_cases e : i = j
  · simp only [e,omitAt,Function.update_self]
    exact refl _
  simp only [omitAt,Function.update_of_ne e]
  exact hd i

theorem mixture (hd : ∀ i, Offset (D i) (E i) (u i))
    (ha : 1 ≤ a) (hb : 1 ≤ b) (l : ∀ i, Chan (D i) a) (r : ∀ i, Chan (E i) b)
    (R : Routing k) (j : Fin k) :
    Offset (route R D j) (route R E j) ((R j).E u) := by
  constructor
  · intro p
    exact (show (R j).E (fun i => gain (D i) p) = (R j).E (fun i => gain (E i) p) +
      (R j).E u by simp only [fun i => (hd i).pay p,Dist.add])
  intro p
  apply av_ext
  intro f hf
  rw [(route_chan R ha l j).out_test p hf,(route_chan R hb r j).out_test p hf]
  exact (R j).eq fun i => ((l i).out_test p hf).symm.trans (by
    rw [(hd i).law,(r i).out_test _ hf])

variable [TopologicalSpace X] {m₀ : Eval X} {U V : X → Rate S} {g : X → ℝ}

theorem mixed (hd : ∀ x, Offset (U x) (V x) (g x)) (h : Mean m₀)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (l : ∀ x, Chan (U x) a) (r : ∀ x, Chan (V x) b)
    (hl : Varies U) (hr : Varies V) (hg : Continuous g) :
    Offset (pool m₀ U) (pool m₀ V) (m₀ g) := by
  constructor
  · intro p
    have ht : Continuous fun x => gain (V x) p := varying_gain @hr continuous_const
    change m₀ (fun x => gain (U x) p) = m₀ (fun x => gain (V x) p) + _
    simp only [fun x => (hd x).pay p,h.add ht hg]
  intro p
  apply av_ext
  intro f hf
  rw [(pool_chan h @hl ha l).out_test p hf,(pool_chan h @hr hb r).out_test p hf]
  exact congrArg m₀ (funext fun x => ((l x).out_test p hf).symm.trans (by
    rw [(hd x).law,(r x).out_test _ hf]))

end Offset


omit [Fintype S] in
theorem stack_singleton (i : Fin k) (L : Rate S) :
    stack (fun j => if j=i then L else skipObs) = L := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      rw [stack_next,ite_eq_left rfl,show Fin.tail (fun j : Fin (k+1) =>
        if j=0 then L else skipObs) = vacant S k by funext j;simp [Fin.tail,vacant],
        stack_blank,together_skip]
    | succ i =>
      rw [stack_next,ite_eq_right (Fin.succ_ne_zero i).symm,skip_together]
      refine Eq.trans ?_ (ih i)
      exact congrArg stack (funext fun j => by simp [Fin.tail])

theorem Offset.rest (i : Fin k) (h : ∀ j, j ≠ i → Offset (D j) skipObs (u j))
    (ha : 1 ≤ a) (l : ∀ j, Chan (D j) a) :
    Offset (stack D) (D i) ((∑ j, u j) - u i) := by
  let V := fun j => if j=i then D i else skipObs
  let v := fun j => u j - if j=i then u i else 0
  have he (j) : Offset (D j) (V j) (v j) := by
    by_cases hj : j=i
    · simp only [V,v,hj,ite_true,sub_self];exact Offset.refl _
    simp only [V,v,hj,ite_false,sub_zero]
    exact h j hj
  have hv (j) : Chan (V j) a := by
    unfold V
    split
    · exact l _
    exact skip_chan ha
  have hu := Offset.series he ha ha l hv
  simpa only [v,V,stack_singleton,sum_sub_distrib,sum_ite_eq',ite_eq_left (mem_univ i)] using hu

end
end Sockets

