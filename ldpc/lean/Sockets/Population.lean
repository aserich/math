module
public import Sockets.Controlled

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

def cell (M : Model S Q k) (q : Dist (Config S n)) (x : Wire n k) :=
  q.image (wire M x)

omit [DecidableEq Y] in
theorem cell_ct' (M : Model S Q k) (x : Wire n k) :
    Continuous fun q => cell M q x := Dist.image_ct _

omit [DecidableEq Y] in
theorem cell_marg (M : Model S Q k) (q : Dist (Config S n)) (x : Wire n k) :
    cell M q x = (marg q x.1).image (M.port x.2) := (q.image_comp _ _).symm

/-- Count a posterior once per free variable socket, separately in each
    class. Multiplicities are deterministic after conditioning on the design. -/
def population (M : Model S Q k) (hA : (free A).Nonempty) (e : Design n tag)
    (q : Dist (Config S n)) (i : Fin k) : Trial Q :=
  lawSum (slotPrior M i) (target tag hA i) fun x => pureLaw (cell M q (e.val x))

theorem population_av (M : Model S Q k) (hA : (free A).Nonempty) (e : Design n tag)
    (q : Dist (Config S n)) (i : Fin k) (hf : Continuous f) :
    av (population M hA e q i) f =
      (target tag hA i).E fun x => f (cell M q (e.val x)) := by
  rw [population,lawSum_av _ _ _ hf]
  simp only [av_pure]

theorem population_ct (M : Model S Q k) (hA : (free A).Nonempty) (e : Design n tag) :
    Continuous (population M hA e) :=
  continuous_pi fun _ => lawSum_ct (F := fun q x => pureLaw (cell M q (e.val x))) _ _
    fun _ => pureLaw_ct.comp (cell_ct' _ _)

theorem population_coord (M : Model S Q k) (hA : (free A).Nonempty) (e : Design n tag)
    (i : Fin k) : Continuous fun q => population M hA e q i :=
  (continuous_apply i).comp (population_ct M hA e)

theorem population_convex (M : Model S Q k) (hA : (free A).Nonempty) (e : Design n tag)
    (i : Fin k) (hf : CTest f) : CTest fun q => av (population M hA e q i) f := by
  refine ⟨(av_ct hf.ct).comp (population_coord _ _ _ _),?_⟩
  intro p q r a b ha hb he h
  simp only [population_av M hA e _ i hf.ct,← Dist.left,← Dist.add]
  exact (target tag hA i).mono fun _ => (image_convex (wire M _) hf).mix ha hb he h

omit [DecidableEq Y] [Fintype Q] in
theorem free_fixed (h : ∀ x, x.1 ∉ free A → σ.val x = x) (x : Wire n k) :
    (σ.val x).1 ∈ free A ↔ x.1 ∈ free A := by
  constructor
  · intro hx
    by_contra hn
    rw [h x hn] at hx
    contradiction
  intro hx
  by_contra hn
  have he := σ.val.injective (h (σ.val x) hn)
  exact hn (he.symm ▸ hx)

omit [Fintype Q] in
theorem target_fixed (hA : (free A).Nonempty) (h : ∀ x, x.1 ∉ free A → σ.val x = x)
    (i : Fin k) (x : Wire n k) : target tag hA i (σ.val x) = target tag hA i x := by
  simp only [target,Dist.prod_apply,lottery_at,free_fixed h,routes_at,wire_tag]

theorem population_fixed (M : Model S Q k) (hA : (free A).Nonempty) (e : Design n tag)
    (h : ∀ x, x.1 ∉ free A → σ.val x = x) :
    population M hA (e*σ) = population M hA e := by
  funext q i
  apply av_ext
  intro f hf
  rw [population_av _ _ _ _ _ hf,population_av _ _ _ _ _ hf]
  have he := Equiv.sum_comp σ.val (fun x => target tag hA i x * f (cell M q (e.val x)))
  simp only [target_fixed hA h] at he
  exact he

variable [Nonempty S] [NeZero n]

def lawAt (M : Model S Q k) (A : Sheet Q k n) (e : Design n tag) (j : ℕ) :=
  out (iid M.prior n) (pinsAt (network M A e) j)

def netLaw (M : Model S Q k) (A : Sheet Q k n) (e : Design n tag) (N : ℕ) :=
  scattered (iid M.prior n) (network M A e) N

def meanLaw (M : Model S Q k) (tag : Fin k → Y) (hA : (free A).Nonempty) (j : ℕ)
    (i : Fin k) :=
  lawSum (slotPrior M i) (wireLaw n tag) fun e =>
    averageLaw (slotPrior M i) (av (lawAt M A e j)) (fun q => population M hA e q i)

theorem meanLaw_av (M : Model S Q k) (tag : Fin k → Y) (hA : (free A).Nonempty) (j : ℕ)
    (i : Fin k) (hf : Continuous f) :
    av (meanLaw M tag hA j i) f = (wireLaw n tag).E fun e =>
      av (lawAt M A e j) (fun q => av (population M hA e q i) f) := by
  rw [meanLaw,lawSum_av _ _ _ hf]
  exact (wireLaw n tag).eq fun _ =>
    av_averageLaw (av_mean _) (population_coord _ _ _ _) _ hf

theorem Ready.mean_grows (h : Ready M tag b) (v : Legal A b)
    (hA : (free A).Nonempty) (i : Fin k) :
    Ascending fun j => meanLaw M tag hA j i := by
  intro j l hj f hf
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [meanLaw_av _ _ _ _ _ hf.ct,meanLaw_av _ _ _ _ _ hf.ct]
  refine (wireLaw n tag).mono fun e => ?_
  unfold lawAt
  rw [pinsAt_add]
  exact ((h.net v e).pin j).learn ((disclosure_block S n).repeatN d).toChan _ _
    (population_convex M hA e i hf)

omit [Fintype Q] in
theorem Ready.net_independent (h : Ready M tag b) (v : Legal A b)
    (e : Design n tag) (N : ℕ) [NeZero N] : WeakDep (netLaw M A e N) (pinError N) :=
  (h.net v e).independent_grid _ _
end
end Sockets

