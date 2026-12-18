module
public import Sockets.Center

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} {n k m d N j l : ℕ} {a b C c t δ ε : ℝ}
  {tag : Fin k → Y} {i u : Fin k} {r z : Fin n} {D E : Fin k → Rate Q}
variable [Fintype S] {M : Model S Q k} {A A' : Sheet Q k n} {e σ τ : Design n tag}
  {K L : Rate (Config S n)} {p : Dist S} {q : Dist (Config S n)}
variable [DecidableEq Y]
variable [Fintype Q] {hA : (free A).Nonempty} {R : Rate Q} {f : Dist Q → ℝ}
  {μ ν : Fin k → Trial Q}
variable [Nonempty S] [NeZero n]

variable {Ψ : Tests Q k}

def rowMap (tag : Fin k → Y) (g : Equiv.Perm (Fin n)) : Design n tag :=
  ⟨Equiv.prodCongr g (Equiv.refl _),fun _ => rfl⟩

omit [DecidableEq Y] [NeZero n] in
@[simp] theorem rowMap_apply (tag : Fin k → Y) (g : Equiv.Perm (Fin n)) (x : Wire n k) :
    (rowMap tag g).val x = (g x.1,x.2) := rfl

omit [Fintype Q] [NeZero n] [Nonempty S] in
theorem Ready.net_shift (l : Ready M tag b) (A : Sheet Q k n)
    (e : Design n tag) (g : Equiv.Perm (Fin n)) :
    pull (network M A e) (shiftSites g) = network M A (rowMap tag g * e) := by
  rw [network,pull_times,pull_stack,pull_stack,network]
  exact congrArg (· ⋆ₛ stack (atRow M A (rowMap tag g * e)))
    (Bundle.rearrange l.site g (W := fun r => pull (observed M r) (shiftSites g))
      fun _ => rfl).symm

omit [Fintype Q] [DecidableEq Y] in
theorem pin_shift (j : ℕ) (g : Equiv.Perm (Fin n)) :
    pull (copies (disclosure S n) j) (shiftSites g) = copies (disclosure S n) j := by
  have he : pull (disclosure S n) (shiftSites g) = disclosure S n := by
    funext f
    exact Dist.uniform_comp g (fun i => revealAt (fun z : Config S n => z i) f)
  induction j with
  | zero => simp
  | succ j ih => rw [copies_next,pull_times,ih,he]

omit [NeZero n] [Nonempty S] in
theorem population_shift (M : Model S Q k) (hA : (free A).Nonempty)
    (e : Design n tag) (g : Equiv.Perm (Fin n)) (q : Dist (Config S n)) :
    population M hA e (q.image (shiftSites g)) = population M hA (rowMap tag g * e) q := by
  funext i
  apply av_ext
  intro f hf
  rw [population_av _ _ _ _ _ hf,population_av _ _ _ _ _ hf]
  exact (target tag hA i).eq fun x => by
    rw [cell_marg,cell_marg,shift_marg,deck_mul,rowMap_apply]

omit [NeZero n] [Nonempty S] in
theorem check_shift (M : Model S Q k) (hA : (free A).Nonempty) (Ψ : Tests Q k)
    (e : Design n tag) (g : Equiv.Perm (Fin n)) (q : Dist (Config S n)) (r : Fin n) :
    checkAt M hA Ψ e r (q.image (shiftSites g)) =
      checkAt M hA Ψ (rowMap tag g * e) (g r) q := by
  rw [checkAt,checkAt,population_shift,shift_marg]
  refine sum_congr rfl fun j _ => ?_
  have hi : idleAt A (rowMap tag g * e) (g r,j) = idleAt A e (r,j) := by
    change idleAt A (rowMap tag g * e) ((rowMap tag g).val (r,j)) = _
    rw [idleAt,mul_inv_rev,deck_mul,deck_inv]
    rfl
  rw [hi]

def meanCheck (M : Model S Q k) (tag : Fin k → Y) (hA : (free A).Nonempty)
    (Ψ : Tests Q k) (j : ℕ) (r : Fin n) :=
  (wireLaw n tag).E fun e => av (lawAt M A e j) (checkAt M hA Ψ e r)

theorem Ready.exchange (l : Ready M tag b) (v : Legal A b)
    (hA : (free A).Nonempty) (h : Balanced Ψ) (j : ℕ) (r z : Fin n) :
    meanCheck M tag hA Ψ j r = meanCheck M tag hA Ψ j z := by
  let g := Equiv.swap r z
  rw [meanCheck,meanCheck,← mean_left (rowMap tag g)
    (fun e => av (lawAt M A e j) (checkAt M hA Ψ e z))]
  refine (wireLaw n tag).eq fun e => ?_
  have he := ((l.net v e).pin j).pull_out (iid M.prior n) (shiftSites g) (h.check_ct M hA e r)
  rw [shift_prior,pinsAt,pull_times,l.net_shift,pin_shift] at he
  simp only [check_shift,show g r = z from Equiv.swap_apply_left _ _] at he
  exact he.symm

theorem Ready.centered (l : Ready M tag b) (v : Legal A b)
    (hA : (free A).Nonempty) (h : Balanced Ψ) (j : ℕ) (r : Fin n) :
    meanCheck M tag hA Ψ j r = 0 := by
  have ht : ∑ z, meanCheck M tag hA Ψ j z = 0 := by
    unfold meanCheck
    rw [← Dist.sum (wireLaw n tag) univ (fun e z => av (lawAt M A e j) (checkAt M hA Ψ e z))]
    refine ((wireLaw n tag).eq (g := fun _ => (0:ℝ)) fun e => ?_).trans (Dist.const _ _)
    rw [← av_sum univ (f := fun q z => checkAt M hA Ψ e z q) (fun z _ => h.check_ct M hA e z)]
    simp only [l.check_zero h,av_const]
  simp only [fun z => l.exchange v hA h j z r,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  exact (mul_eq_zero.mp ht).resolve_left (ne_of_gt (cast_pos n))

end
end Sockets

