module
public import Sockets.Exchange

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

variable {V : Finset (Fin n)} {R : Finset (Fin (n+1))} {σ' : Design (n+1) tag}

structure Remap (V : Finset (Fin n)) (σ : Design n tag) : Prop where
  rows : ∃ g : Equiv.Perm (Fin n), (∀ r, g r ∈ V ↔ r ∈ V) ∧
    ∀ r ∈ V, ∀ j, σ.val (r,j) = (g r,j)

omit [NeZero n] [DecidableEq Y] in
theorem Remap.mem (h : Remap V σ) (x : Wire n k) : (σ.val x).1 ∈ V ↔ x.1 ∈ V := by
  obtain ⟨g,hg,h⟩ := h.rows
  constructor
  · intro hx
    have hu : g (g.symm (σ.val x).1) ∈ V := (g.apply_symm_apply _).symm ▸ hx
    have hw := h _ ((hg _).mp hu) (σ.val x).2
    rw [Equiv.apply_symm_apply,Prod.mk.eta] at hw
    exact (σ.val.injective hw) ▸ ((hg _).mp hu)
  intro hx
  rcases x with ⟨r,j⟩
  rw [h r hx j]
  exact (hg _).mpr hx

omit [NeZero n] [DecidableEq Y] in
theorem Remap.free (h : Remap V σ) (Q : Type) (x : Wire n k) :
    (σ.val x).1 ∈ Sockets.free (cold Q k V) ↔ x.1 ∈ Sockets.free (cold Q k V) := by
  simp only [free_cold,mem_compl,h.mem]

omit [NeZero n] [DecidableEq Y] in
theorem Remap.idle (h : Remap V σ) (Q : Type) (e : Design n tag) (x : Wire n k) :
    idleAt (cold Q k V) (e*σ) x = idleAt (cold Q k V) e x := by
  have he := h.free Q (σ⁻¹.val (e⁻¹.val x))
  rw [deck_inv'] at he
  simp only [idleAt,mul_inv_rev,deck_mul,← he]

omit [NeZero n] [Nonempty S] [Fintype Q] in
theorem Remap.network (h : Remap V σ) (l : Ready M tag b) (e : Design n tag) :
    Sockets.network M (cold Q k V) (e*σ) = Sockets.network M (cold Q k V) e := by
  obtain ⟨g,hg,h⟩ := h.rows
  rw [Sockets.network,Sockets.network]
  congr 1
  symm
  refine Bundle.rearrange (l.row (legal_cold V l.ge) e) g ?_
  intro r
  by_cases hr : r ∈ V
  · rw [atRow,atRow,cold,cold,ite_eq_left hr,ite_eq_left ((hg _).mpr hr)]
    congr 1
    exact funext fun q => funext fun j => by rw [readRow,readRow,deck_mul,h _ hr j]
  rw [atRow_empty _ _ (by rw [free_cold,mem_compl,hg];exact hr),
    atRow_empty _ _ (by rw [free_cold,mem_compl];exact hr)]

omit [NeZero n] [Nonempty S] in
theorem Remap.population (h : Remap V σ) (M : Model S Q k)
    (hA : (Sockets.free (cold Q k V)).Nonempty) (e : Design n tag) :
    Sockets.population M hA (e*σ) = Sockets.population M hA e := by
  funext q i
  apply av_ext
  intro f hf
  rw [population_av _ _ _ _ _ hf,population_av _ _ _ _ _ hf]
  have hu (x) : target tag hA i (σ.val x) = target tag hA i x := by
    simp only [target,Dist.prod_apply,lottery_at,h.free,routes_at,wire_tag]
  have he := Equiv.sum_comp σ.val (fun x => target tag hA i x * f (cell M q (e.val x)))
  simp only [hu] at he
  exact he

omit [NeZero n] [Nonempty S] in
theorem Remap.check (h : Remap V σ) (M : Model S Q k)
    (hA : (Sockets.free (cold Q k V)).Nonempty) (Ψ : Tests Q k)
    (e : Design n tag) (r : Fin n) :
    checkAt M hA Ψ (e*σ) r = checkAt M hA Ψ e r := by
  funext q
  simp only [checkAt,h.idle,h.population]

theorem Remap.assess (h : Remap R σ') (l : Ready M tag b)
    (hT : (Sockets.free (cold Q k R)).Nonempty) (Ψ : Tests Q k)
    (N : ℕ) (α₀ : ℝ) (e : Design (n+1) tag) :
    Sockets.assess M hT Ψ N α₀ (e*σ') = Sockets.assess M hT Ψ N α₀ e := by
  rw [Sockets.assess,Sockets.assess,h.network l,h.check]

end
end Sockets

