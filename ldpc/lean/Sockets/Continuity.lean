module
public import Sockets.Model

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {k : ℕ} {a b d t s : ℝ} {μ ν : Fin k → Trial Q}
  {D E : Fin k → Rate Q} {p : Dist Q} {i j : Fin k} {Z : Type} [TopologicalSpace Z]

variable {S : Type} [Fintype S] {M : Model S Q k} {x y : Exposure Q k}

variable {G : Z → Fin k → Rate Q} {U : Z → Fin k → Trial Q} {P : Z → Exposure Q k}

omit [Fintype Q] in
theorem Sound.F_ct (h : Sound M b) (hg : ∀ i, Varies fun z => G z i) :
    Continuous fun z => F M (G z) :=
  single_ct (G := fun z => deliver M.routing M.port (G z)) h.loc M.prior
    (deliver_var (G := G) M.routing M.port hg)

theorem Sound.cavity_ct (h : Sound M b) (hg : ∀ i, Varies fun z => G z i)
    (r : ∀ z i, Chan (G z i) b) : Continuous fun z => cavity M (G z) :=
  continuous_pi fun i => lawSum_ct (F := fun z => report M.prior M.port
    (hole M.prior M.localObs (deliver M.routing M.port (G z))))
    (slotPrior M i) (M.routing i)
    (fun j => (project_ct M.prior (M.port j)).comp (hole_ct (G := fun z => deliver M.routing M.port (G z)) h.loc h.ge M.prior
      (fun z => deliver_chan _ _ h.ge (r z)) (deliver_var (G := G) _ _ hg) j))

structure Changes (P : Z → Exposure Q k) : Prop where
  time : Continuous fun z => (P z).time
  coord : ∀ i, Varies fun z => (P z).extra i

omit [Fintype Q] in
theorem Allowed.const (l : Allowed x b) : Changes fun _ : Z => x :=
  ⟨continuous_const,fun i => (l.valid i).fixed⟩

omit [Fintype Q] in
theorem varies_stage {T : Z → ℝ} (ht : Continuous T) :
    Changes fun z => stage Q k (T z) := by
  refine ⟨ht,?_⟩
  intro i A _ a f ha hf
  exact ((continuous_const.sub ht).comp ha).mul
    (hf.comp (continuous_id.prodMk (continuous_const (y := (1 : Q → ℝ)))))

theorem Sound.vary_sent (h : Sound M b) (hp : Changes P)
    (hu : Continuous U) (i : Fin k) : Varies fun z => sent M (P z) (U z) i := by
  intro A _ a f ha hf
  exact (hp.coord i ha hf).add (((hp.time.comp ha).mul
    (message_var h.fac.toRegular i (hu.comp ha) hf)))

theorem Sound.B_vary (h : Sound M b) (hp : Changes P) (r : ∀ z, Allowed (P z) b)
    (hu : Continuous U) : Continuous fun z => B M (P z) (U z) :=
  h.cavity_ct (G := fun z => sent M (P z) (U z)) (h.vary_sent hp hu)
    (fun z => h.sent_chan (r z) (U z))

theorem Sound.J_vary (h : Sound M b) (hp : Changes P) (hu : Continuous U) :
    Continuous fun z => J M (P z) (U z) :=
  (h.F_ct (G := fun z => sent M (P z) (U z)) (h.vary_sent hp hu)).sub
    ((continuous_const.mul hp.time).mul ((H_ct h.fac.toRegular).comp hu))

theorem Sound.B_ct (h : Sound M b) (r : Allowed x b) : Continuous (B M x) :=
  h.B_vary (P := fun _ => x) r.const (fun _ => r) continuous_id

theorem Sound.J_ct (h : Sound M b) (r : Allowed x b) : Continuous (J M x) :=
  h.J_vary (P := fun _ => x) r.const continuous_id
end
end Sockets

