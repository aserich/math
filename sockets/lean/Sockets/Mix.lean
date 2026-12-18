module
public import Sockets.Site

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S : Type} {L K M N : Rate S} {a b d : ℝ} {u v : S → ℝ}

variable [Fintype S] {p q : Dist S} {f g : Dist S → ℝ} {μ ν : Trial S}

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {E : Eval X} {G H : X → Rate S}

/-- The experiment descriptor is observed along with its output. -/
def pool {S X : Type} (E : Eval X) (G : X → Rate S) : Rate S :=
  fun f => E (fun x => G x f)

omit [Fintype S] in
theorem pool_rules (r : Mean E) (v : Varies G) (h : ∀ x, Regular (G x)) :
    Rules (pool E G) where
  add := by
    intro f g hf hg
    unfold pool
    simp only [fun x => (h x).add hf hg]
    exact r.add (Varies.ct @v hf) (Varies.ct @v hg)
  left := by
    intro c f hf
    unfold pool
    simp only [fun x => (h x).left c hf]
    exact r.left c (Varies.ct @v hf)
  vary := by
    intro A _ f hf
    exact r.vary (f := fun z x => G x (f z)) (v (a := Prod.snd)
      (f := fun z => f z.1) continuous_snd (hf.comp (continuous_fst.fst.prodMk continuous_snd)))

omit [Fintype S] in
theorem pool_reg (r : Mean E) (v : Varies G) (h : ∀ x, Regular (G x)) :
    Regular (pool E G) where
  toRules := pool_rules r @v h
  swap := by
    intro A _ U u c f hf
    have hc : Continuous (Function.uncurry (fun x a => G x (fun y => f y a))) :=
      v (a := Prod.fst) (f := fun z y => f y z.2)
        continuous_fst (hf.comp (continuous_snd.prodMk continuous_fst.snd))
    unfold pool
    rw [← r.swap u c hc]
    exact congrArg E (funext fun x => (h x).swap u c hf)

omit [Fintype S] in
theorem pool_chan (r : Mean E) (v : Varies G) (hb : 1 ≤ b) (h : ∀ x, Chan (G x) b) :
    Chan (pool E G) b := by
  refine ⟨⟨pool_reg r @v (fun x => (h x).toRegular),hb,?_⟩,?_,?_⟩
  · intro f hf hx
    exact r.pos (Varies.ct @v hf) (fun x _ => (h x).supp hf hx)
  · change E (fun x => mass (G x)) = 1
    simp only [fun x => (h x).unit,r.const]
  intro i
  simp only [pool,fun x => (h x).coord i,r.const]

omit [Fintype S] in
theorem pool_mono (r : Mean E) (v : Varies G) (w : Varies H)
    (h : ∀ x, Finer (G x) (H x)) :
    Finer (pool E G) (pool E H) :=
  fun _ hf => r.mono (Varies.ct @v hf.ct) (Varies.ct @w hf.ct) fun x => h x _ hf

omit [Fintype S] in
theorem pool_vary {U : Z → Eval X} {V : Z → X → Rate S}
    (r : Varies U) (v : Varies (Function.uncurry V)) :
    Varies fun z => pool (U z) (V z) := by
  intro A _ a f ha hf
  exact r ha (f := fun z x => V (a z) x (f z))
    (v (a := fun z : A × X => (a z.1,z.2)) (f := fun z => f z.1)
    ((ha.comp continuous_fst).prodMk continuous_snd)
    (hf.comp (continuous_fst.fst.prodMk continuous_snd)))

theorem pool_gain (r : Mean E) (v : Varies G) (h : ∀ x, Regular (G x)) (μ : Trial S) :
    av μ (gain (pool E G)) = E fun x => av μ (gain (G x)) := by
  simp only [(pool_reg r @v h).gain_av, fun x => (h x).gain_av,pool]

def averageLaw (p : Dist S) (E : Eval X) (F : X → Trial S) :=
  lawOf p (fun f => E fun x => av (F x) f)

theorem av_averageLaw (r : Mean E) {F : X → Trial S} (hc : Continuous F)
    (p : Dist S) (hf : Continuous f) :
    av (averageLaw p E F) f = E fun x => av (F x) f := by
  apply av_lawOf p _ hf
  constructor
  · intro f g hf hg
    simp only [fun x => av_add (F x) hf hg]
    exact r.add ((av_ct hf).comp hc) ((av_ct hg).comp hc)
  · intro c f hf
    simp only [av_left]
    exact r.left c ((av_ct hf).comp hc)
  · intro f g hf hg h
    exact r.mono ((av_ct hf).comp hc) ((av_ct hg).comp hc)
      (fun x => av_mono _ hf hg h)
  simp [av_const,r.const]
end
end Sockets

