module
public import Sockets.Port
public import Sockets.Jensen

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {k : ℕ} {a b d t s : ℝ} {μ ν : Fin k → Trial Q}
  {D E : Fin k → Rate Q} {p : Dist Q} {i j : Fin k} {Z : Type} [TopologicalSpace Z]

/-- A batch has one joint hidden state, an observed local channel, and k
    variable sockets. On the other side each copy has k factor sockets.
    Each matching class will give a symmetric stochastic routing matrix. -/
structure Model (S Q : Type) [Fintype S] (k : ℕ) where
  prior : Dist S
  localObs : Rate S
  port : Fin k → S → Q
  factor : Rate (Config Q k)
  routing : Routing k

variable {S : Type} [Fintype S]

structure Sound (M : Model S Q k) (b : ℝ) : Prop where
  loc : Chan M.localObs b
  fac : Chan M.factor b
  sym : Symmetric M.routing

structure Exposure (Q : Type) (k : ℕ) where
  time : ℝ
  extra : Fin k → Rate Q

/-- At each factor slot the unused mass is already included as a null. -/
structure Allowed (x : Exposure Q k) (b : ℝ) : Prop where
  time : x.time ∈ Set.Icc (0:ℝ) 1
  valid : ∀ i, Valid (x.extra i) b
  size : ∀ i, mass (x.extra i) = 1 - x.time
  coord : ∀ i c, x.extra i (fun v => v c) = 1 - x.time

def stage (Q : Type) (k : ℕ) (t : ℝ) : Exposure Q k :=
  ⟨t, fun _ => (1-t) • skipObs⟩

omit [Fintype Q] in
theorem stage_allowed (Q : Type) (k : ℕ) (hb : 1 ≤ b) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Allowed (stage Q k t) b := by
  refine ⟨ht,fun _ => (skip_chan hb).scale (sub_nonneg.mpr ht.2),?_,?_⟩
  · intro i
    simp [stage,mass,skipObs,point]
  intro i c
  simp [stage,skipObs,point]

variable {M : Model S Q k} {x y : Exposure Q k}

omit [Fintype Q] in
theorem Sound.ge (h : Sound M b) : 1 ≤ b := h.loc.ge

def sent (M : Model S Q k) (x : Exposure Q k) (μ : Fin k → Trial Q) (i : Fin k) : Rate Q :=
  x.extra i + x.time • message M.factor μ i

def receive (M : Model S Q k) (x : Exposure Q k) (μ : Fin k → Trial Q) :=
  deliver M.routing M.port (sent M x μ)

def F (M : Model S Q k) (D : Fin k → Rate Q) :=
  single M.prior M.localObs (deliver M.routing M.port D)

def slotPrior (M : Model S Q k) (i : Fin k) :=
  ((M.routing i).prod M.prior).image (fun z => M.port z.1 z.2)

def cavity (M : Model S Q k) (D : Fin k → Rate Q) :=
  transposeLaws M.routing (slotPrior M)
    (report M.prior M.port (hole M.prior M.localObs (deliver M.routing M.port D)))

def B (M : Model S Q k) (x : Exposure Q k) (μ : Fin k → Trial Q) := cavity M (sent M x μ)

def J (M : Model S Q k) (x : Exposure Q k) (μ : Fin k → Trial Q) :=
  F M (sent M x μ) - ((k:ℝ)-1)*x.time * H M.factor μ

def Maximum (M : Model S Q k) (x : Exposure Q k) (c : ℝ) :=
  ∃ μ, B M x μ = μ ∧ J M x μ = c ∧ ∀ ν, B M x ν = ν → J M x ν ≤ c

theorem Sound.sent_chan (h : Sound M b) (r : Allowed x b) (μ : Fin k → Trial Q) (i : Fin k) :
    Chan (Sockets.sent M x μ i) b := by
  have v := message_chan h.fac μ i
  refine ⟨(r.valid i).plus (v.scale r.time.1),?_,?_⟩
  · rw [Sockets.sent,mass_add,mass_smul,r.size,v.unit];ring
  intro c
  rw [Sockets.sent,Pi.add_apply,Pi.smul_apply,smul_eq_mul,r.coord,v.coord];ring

theorem Sound.receive_chan (h : Sound M b) (r : Allowed x b) (μ : Fin k → Trial Q) (i : Fin k) :
    Chan (Sockets.receive M x μ i) b :=
  deliver_chan M.routing M.port h.ge (h.sent_chan r μ) i

theorem Sound.B_bary (h : Sound M b) (r : Allowed x b) (μ : Fin k → Trial Q) (i : Fin k) :
    Bary (slotPrior M i) (B M x μ i) :=
  routed_bary M.routing M.port M.prior (slotPrior M) (hole_bary h.loc h.ge
    (h.receive_chan r μ) M.prior) i

theorem Sound.cavity_mono (h : Sound M b) (r : ∀ i, Chan (D i) b)
    (s : ∀ i, Chan (E i) b) (ho : ∀ i, Finer (D i) (E i)) :
    Ordered (cavity M D) (cavity M E) :=
  transpose_mono _ _ (fun j => project_mono _ _ (hole_mono h.loc h.ge (deliver_chan M.routing M.port h.ge r)
    (deliver_chan M.routing M.port h.ge s) (deliver_order M.routing M.port ho) M.prior j))

theorem Sound.sent_mono (h : Sound M b) (r : Allowed x b) (ho : Ordered μ ν) (i : Fin k) :
    Finer (sent M x μ i) (sent M x ν i) :=
  (Finer.refl _).add ((message_mono h.fac ho i).scale r.time.1)

theorem Sound.B_mono (h : Sound M b) (r : Allowed x b) (ho : Ordered μ ν) :
    Ordered (B M x μ) (B M x ν) :=
  h.cavity_mono (h.sent_chan r μ) (h.sent_chan r ν) (h.sent_mono r ho)

theorem Sound.F_tangent (h : Sound M b) (r : ∀ i, Chan (D i) b) (s : ∀ i, Chan (E i) b)
    (ho : (∀ i, Finer (D i) (E i)) ∨ (∀ i, Finer (E i) (D i))) :
    (∑ i, av (cavity M D i) (gain (E i))) - (∑ i, av (cavity M D i) (gain (D i))) ≤
      F M E - F M D := by
  have ht := single_tangent h.loc h.ge (deliver_chan M.routing M.port h.ge r)
    (deliver_chan M.routing M.port h.ge s) (ho.imp (deliver_order _ _) (deliver_order _ _)) M.prior
  rw [sum_sub_distrib,deliver_gain h.sym M.prior (slotPrior M) M.port _ s h.ge,
    deliver_gain h.sym M.prior (slotPrior M) M.port _ r h.ge] at ht
  exact ht
end
end Sockets

