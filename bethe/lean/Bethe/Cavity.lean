module
public import Bethe.Stationary

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T : Tree} {c W L s t : ℝ} {d k r n : ℕ} {x y : T.V → ℝ}

variable {u p : T.V → ℕ → ℝ} {a b : T.V → ℝ}


def receive (T : Tree) (c : ℝ) (u : T.V → ℕ → ℝ) (v : T.V) (i : ℕ) :=
  g c (T.w v i) (T.flip u v i)
def total (T : Tree) (c : ℝ) (b : T.V → ℝ) (u : T.V → ℕ → ℝ) (v : T.V) :=
  b v + T.star (T.receive c u) v
def update (T : Tree) (c : ℝ) (b : T.V → ℝ) (u : T.V → ℕ → ℝ) (v : T.V) (i : ℕ) :=
  b v + ∑ j ∈ (T.ports v).erase i, T.receive c u v j

def Messages (T : Tree) (u : T.V → ℕ → ℝ) := ∀ i, Measurable fun v => u v i
def Nonneg (T : Tree) (u : T.V → ℕ → ℝ) :=
  ∀ᵐ v ∂T.μ, ∀ i ∈ T.ports v, 0 ≤ u v i
def Below (T : Tree) (p u : T.V → ℕ → ℝ) :=
  ∀ᵐ v ∂T.μ, ∀ i ∈ T.ports v, p v i ≤ u v i

structure Solves (T : Tree) (c : ℝ) (b : T.V → ℝ) (u : T.V → ℕ → ℝ) : Prop where
  meas : T.Messages u
  eqn : ∀ᵐ v ∂T.μ, ∀ i ∈ T.ports v, u v i = T.update c b u v i

structure BP (T : Tree) (c : ℝ) (x : T.V → ℝ) (u : T.V → ℕ → ℝ) : Prop where
  solved : T.Solves c T.b u
  nonneg : T.Nonneg u
  root : ∀ᵐ v ∂T.μ, x v = spin c (T.total c T.b u v)

def msg (T : Tree) (c : ℝ) (x : T.V → ℝ) (v : T.V) (i : ℕ) :=
  logOdds c (send c (T.w v i) (x v) (x (T.move v i)))

theorem update_add (T : Tree) (c : ℝ) (b : T.V → ℝ) (u : T.V → ℕ → ℝ)
    (v : T.V) (i : ℕ) (hi : i ∈ T.ports v) :
    T.update c b u v i + T.receive c u v i = T.total c b u v := by
  rw [update,add_assoc,sum_erase_add _ _ hi];rfl

theorem Solves.balance (h : T.Solves c b u) :
    ∀ᵐ v ∂T.μ, ∀ i ∈ T.ports v, u v i + T.receive c u v i = T.total c b u v := by
  filter_upwards [h.eqn] with v hv i hi
  rw [hv i hi,T.update_add c b u v i hi]

theorem Messages.received (h : T.Messages u) (c : ℝ) : T.Messages (T.receive c u) := by
  intro i
  have h1 := T.mflip h i
  have h2 := T.mw i
  unfold receive g
  fun_prop

theorem Messages.total (h : T.Messages u) (c : ℝ) (hb : Measurable b) :
    Measurable (T.total c b u) := hb.add (T.mstar (h.received c))

theorem Solves.zero (T : Tree) (c : ℝ) : T.Solves c (fun _ => 0) (fun _ _ => 0) :=
  ⟨fun _ => measurable_const,Eventually.of_forall fun v i _ => by simp [update,receive,flip]⟩

theorem Trial.msg_m (hx : T.Trial c x) (hc : 0 < c) : T.Messages (T.msg c x) := by
  intro i
  have h := meas_send hc (T.mw i) hx.meas (hx.meas.comp (T.mm i)) (fun _ => T.hw _ _)
    (hx.unit hc) (fun _ => hx.unit hc _)
  exact ((measurable_const.mul h).div (measurable_const.sub h)).log

theorem Stationary.interior (h : T.Stationary c x) (hc : 0 < c) :
    ∀ᵐ v ∂T.μ, 0 < x v ∧ x v < 1 := by
  filter_upwards [h] with v hv
  rw [hv];exact ⟨spin_pos hc _,spin_lt hc _⟩

theorem Trial.sent (hx : T.Trial c x) (hc : 0 < c) {v : T.V} (h : 0 < x v ∧ x v < 1)
    (i : ℕ) :
    spin c (T.msg c x v i) = send c (T.w v i) (x v) (x (T.move v i)) := by
  obtain ⟨h0,h1⟩ := (send_fit hc (T.hw v i) (hx.unit hc v) (hx.unit hc (T.move v i))).send_inner
    hc (T.hw _ _) h.1 h.2
  exact spin_odds hc h0 h1

theorem Stationary.received (h : T.Stationary c x) (hx : T.Trial c x) (hc : 0 < c) :
    ∀ᵐ v ∂T.μ, ∀ i ∈ T.ports v, T.receive c (T.msg c x) v i =
      incoming c (T.w v i) (x v) (x (T.move v i)) := by
  filter_upwards [T.ae_move (h.interior hc)] with v hv i hi
  rw [receive,flip,g_shift hc (T.hw v i),hx.sent hc (hv i hi),T.same v i hi,T.reverse v i hi]
  rfl

theorem Stationary.root (h : T.Stationary c x) (hx : T.Trial c x) (hc : 0 < c) :
    ∀ᵐ v ∂T.μ, x v = spin c (T.total c T.b (T.msg c x) v) := by
  filter_upwards [h,h.received hx hc] with v hv hh
  exact hv.trans (congrArg (spin c) (congrArg (T.b v + ·) (sum_congr rfl fun i hi => (hh i hi).symm)))

theorem Stationary.solves (h : T.Stationary c x) (hx : T.Trial c x) (hc : 0 < c) :
    T.Solves c T.b (T.msg c x) := by
  refine ⟨hx.msg_m hc,?_⟩
  filter_upwards [h.root hx hc,h.received hx hc,h.interior hc] with v hv hr hi i he
  apply add_right_cancel (b:=T.receive c (T.msg c x) v i)
  rw [T.update_add _ _ _ _ _ he,← odds_spin hc (T.total _ _ _ v),← hv,hr i he]
  have hf := send_fit hc (T.hw v i) (hx.unit hc v) (hx.unit hc (T.move v i))
  exact (hf.odds hc (T.hw v i) hi.1 hi.2).symm

end
end Bethe.Tree
