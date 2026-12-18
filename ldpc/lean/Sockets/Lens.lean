module
public import Sockets.Expansion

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

variable {T : Sheet Q k (n+1)} {hT : (free T).Nonempty} [NeZero N] {α₀ : ℝ}

variable {G : Rate (Config S (n+1))} {F : Dist (Config S (n+1)) → ℝ}

omit [Fintype Q] [DecidableEq Y] in
theorem oldPins_join (L : Rate (Config S n)) (g : Block G a) (j : ℕ) :
    oldPins (pull L old ⋆ₛ G) j = pull (pinsAt L j) old ⋆ₛ G := by
  rw [oldPins,pinsAt,pull_times,together_assoc,
    g.exchange (((disclosure_block S n).repeatN j).map old),together_assoc]

omit [Fintype Q] [DecidableEq Y] in
theorem Block.fee_join (l : Block L b) (g : Block G a) (p : Dist S) (q : Dist (Config S n))
    (hf : Continuous F) (α₀ : ℝ) (j : ℕ) :
    fee (adjoin p q) F α₀ (oldPins (pull L old ⋆ₛ G) j) =
      α₀ * (gain (pinsAt L j) q +
        av (out q (pinsAt L j)) (fun x => gain G (adjoin p x))) -
        Sockets.atomicOut q (pinsAt L j) (fun x => Sockets.atomicOut (adjoin p x) G F) := by
  have r := l.pin j
  have hc : Continuous (fun x => av (out x G) F) := (av_ct hf).comp g.out_ct
  rw [fee,oldPins_join _ g,(r.map old).chain g.toChan,(r.map old).tower g.toChan _ hf,
    gain_pull,adjoin_old,r.out_adjoin _ _ g.gain_ct,r.out_adjoin _ _ hc]
  simp only [fun x => g.atomicOut_eq (adjoin p x) hf]
  rw [r.atomicOut_eq q (f := fun u => av (out (adjoin p u) G) F) (hc.comp (adjoin_ct p))]

omit [Fintype Q] in
theorem Ready.fee_grid (l : Ready M tag b) (v : Legal A b)
    (e : Design n tag) (g : Block G a) (hf : Continuous F) (α₀ : ℝ) (N : ℕ) [NeZero N] :
    grid N (fun j => fee (iid M.prior (n+1)) F α₀
      (oldPins (pull (network M A e) old ⋆ₛ G) j)) =
      α₀ * (grid N (fun j => instanceGain M A j e) +
        av (netLaw M A e N) (fun x => gain G (adjoin M.prior x))) -
        finiteLaw M A e N (fun x => atomicOut (adjoin M.prior x) G F) := by
  simp only [← adjoin_iid M.prior n,(l.net v e).fee_join g _ _ hf]
  rw [grid_sub,grid_left,grid_add,netLaw,scattered,
    av_gridLaw _ _ _ (f := fun x => gain G (adjoin M.prior x)) (g.gain_ct.comp (adjoin_ct M.prior))]
  rfl

theorem Ready.assess_exact (l : Ready M tag b) (v : Legal A b)
    (hA : (free A).Nonempty) (hT : (free T).Nonempty)
    {φ : Design n tag → Design (n+1) tag} {I : Type} [Fintype I] [DecidableEq I]
    (s : I → Wire n k) {R : Rate (S × (I → Q))} (g : Block R a)
    (hf : ∀ e, network M T (φ e) = pull (network M A e) old ⋆ₛ
      pull R (insertMap M (e.val ∘ s)))
    (h : Balanced Ψ) (α₀ : ℝ) (N : ℕ) [NeZero N] :
    (wireLaw n tag).E (fun e => assess M hT Ψ N α₀ (φ e)) =
      α₀ * (pinTotal M tag A N + panel M tag hA N s (rootPay M.prior R)) -
        traceLaw M tag A N s R (fun z => checkAt M hT Ψ (φ z.1) 0 z.2.2) := by
  let G (e : Design n tag) := pull R (insertMap M (e.val ∘ s))
  let D (j : ℕ) (e : Design n tag) := instanceGain M A j e
  have hv (e : Design n tag) : assess M hT Ψ N α₀ (φ e) =
      α₀ * (grid N (fun j => D j e) + av (netLaw M A e N) (fun x =>
        rootPay M.prior R (population M hA e x) (collect M x (e.val ∘ s)))) -
        finiteLaw M A e N (fun x => atomicOut (adjoin M.prior x) (G e)
          (checkAt M hT Ψ (φ e) 0)) := by
    rw [assess,hf,l.fee_grid v e (g.map _) (h.check_ct M hT (φ e) 0)]
    simp only [fun x => insert_gain M.prior M (e.val ∘ s) R (population M hA e x) x]
    rfl
  simp only [hv,Dist.sub,Dist.left,Dist.add]
  rw [uni_grid (wireLaw n tag) N (fun e j => D j e)]
  rfl

end
end Sockets

