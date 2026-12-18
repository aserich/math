module
public import Sockets.SiteSplit

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

/-- Multiplicities are given by repeating entries in a batch. There are
    d individuals, m factors, and k sockets on each side per batch.
    Index the two socket lists so corresponding entries have equal tags.
    A variable and factor entry with the same index have no special link. -/
structure Profile (Q Y : Type) [Fintype Q] (d m k : ℕ) where
  prior : Fin d → Dist Q
  obs : Fin d → Rate Q
  home : Fin k → Fin d
  check : Fin k → Fin m
  fac : Fin m → Rate (Config Q k)
  tag : Fin k → Y

variable {Q Y : Type} [Fintype Q] [DecidableEq Y] {k d m n : ℕ} {a b c h t : ℝ}
  {P : Profile Q Y d m k} {μ ν : Fin k → Trial Q} {i j : Fin k}

namespace Profile

structure Good (P : Profile Q Y d m k) (b : ℝ) : Prop where
  ge : 1 ≤ b
  obs : ∀ i, Block (P.obs i) b
  fac : ∀ i, Block (P.fac i) b
  loc : Localized P.check P.fac

def model (P : Profile Q Y d m k) : Model (Config Q d) Q k :=
  ⟨joint P.prior,testRow P.obs,fun j z => z (P.home j),stack P.fac,routes P.tag⟩

def factors (P : Profile Q Y d m k) (t : ℝ) (μ : Fin k → Trial Q) (j : Fin k) :=
  (1-t) • skipObs + t • message (P.fac (P.check j)) μ j

def received (P : Profile Q Y d m k) (t : ℝ) (μ : Fin k → Trial Q) :=
  route (routes P.tag) (factors P t μ)

def root (P : Profile Q Y d m k) (t : ℝ) (μ : Fin k → Trial Q) :=
  sites P.home P.obs (received P t μ)

def without (P : Profile Q Y d m k) (t : ℝ) (μ : Fin k → Trial Q) (j : Fin k) :=
  let i := P.home j
  hole (P.prior i) (P.obs i) (keepFor P.home (received P t μ) i) j

def step (P : Profile Q Y d m k) (t : ℝ) (μ : Fin k → Trial Q) (i : Fin k) :=
  lawSum (P.prior (P.home i)) (routes P.tag i) (P.without t μ)

/-- The coefficient of H_b in the second term is the arity of b minus one.
    This form also covers an isolated, zero-arity factor. -/
def worth (P : Profile Q Y d m k) (t : ℝ) (μ : Fin k → Trial Q) :=
  (∑ i, gain (root P t μ i) (P.prior i)) -
    t * ((∑ j, H (P.fac (P.check j)) μ) - ∑ r, H (P.fac r) μ)

def value (P : Profile Q Y d m k) (t : ℝ) (μ : Fin k → Trial Q) := worth P t μ / d

def perVariable (P : Profile Q Y d m k) (n : ℕ) := density P.model P.tag n / d

def shift (P : Profile Q Y d m k) (t : ℝ) (μ : Fin k → Trial Q) (i : Fin k) :=
  (routes P.tag i).E fun j => t * (H (stack P.fac) μ - H (P.fac (P.check j)) μ)

theorem Good.ready (l : Good P b) :
    Ready P.model P.tag (max (max (b^d) (b^m)) (Fintype.card (Config Q d):ℝ)) :=
  ⟨(testRow_block l.ge l.obs).wider ((le_max_left _ _).trans (le_max_left _ _)),
    (stack_block l.ge l.fac).wider ((le_max_right _ _).trans (le_max_left _ _)),le_max_right _ _,rfl⟩

theorem Good.feeds (l : Good P b) (ht : t ∈ Set.Icc (0:ℝ) 1) (μ : Fin k → Trial Q)
    (j : Fin k) : Chan (P.received t μ j) b :=
  route_chan _ l.ge (fun i => convex_chan (message_chan (l.fac (P.check i)).toChan μ i) ht) j

theorem Good.raw (l : Good P b) (ht : t ∈ Set.Icc (0:ℝ) 1) (μ : Fin k → Trial Q)
    (j : Fin k) : Chan (liftTo P.home (P.received t μ) j) b :=
  (l.feeds ht μ j).lift_map _

theorem Good.whole (l : Good P b) (ht : t ∈ Set.Icc (0:ℝ) 1) (μ : Fin k → Trial Q)
    (j : Fin k) : Chan (receive P.model (stage Q k t) μ j) (b^m) :=
  deliver_chan _ _ (one_le_pow₀ l.ge) (fun i =>
    convex_chan (message_chan (stack_block l.ge l.fac).toChan μ i) ht) j

theorem step_equal (P : Profile Q Y d m k) (t : ℝ) (μ : Fin k → Trial Q) (e : P.tag i = P.tag j) :
    P.step t μ i = P.step t μ j := by
  apply av_ext
  intro f hf
  rw [step,step,lawSum_av _ _ _ hf,lawSum_av _ _ _ hf,routes_equal e]

end Profile

end
end Sockets

