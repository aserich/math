module
public import Sockets.Route

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S T : Type} [Fintype S] [Fintype T] {p : Dist S} {μ ν : Trial S}
  {L K : Rate T} {a b : ℝ} {f : Dist T → ℝ} {Z : Type} [TopologicalSpace Z]

/-- Socket j carries a prescribed function of the hidden state. This lets
    different individuals in a batch contribute to a common matching class. -/
def project (p : Dist S) (v : S → T) (μ : Trial S) : Trial T :=
  lawOf (p.image v) fun g => av μ fun q => g (q.image v)

theorem project_av (p : Dist S) (v : S → T) (μ : Trial S) (hf : Continuous f) :
    av (project p v μ) f = av μ fun q => f (q.image v) := by
  apply av_lawOf _ _ hf
  constructor
  · intro f g hf hg
    exact av_add μ (hf.comp (Dist.image_ct v)) (hg.comp (Dist.image_ct v))
  · intro c f _
    exact av_left μ _ _
  · intro f g hf hg h
    exact av_mono μ (hf.comp (Dist.image_ct v)) (hg.comp (Dist.image_ct v)) (fun _ => h _)
  exact av_const μ _

theorem project_ct (p : Dist S) (v : S → T) : Continuous (project p v) := by
  refine law_ct fun f hf => ?_
  simp only [project_av p v _ hf]
  exact av_ct (hf.comp (Dist.image_ct v))

theorem project_bary (h : Bary p μ) (v : S → T) :
    Bary (p.image v) (project p v μ) := by
  classical
  intro i
  rw [project_av p v μ (Dist.continuous_apply i)]
  exact h.linear (fun x => if v x = i then 1 else 0)

theorem image_convex (v : S → T) (hf : CTest f) : CTest fun q : Dist S => f (q.image v) := by
  classical
  refine ⟨hf.ct.comp (Dist.image_ct v),?_⟩
  intro p q r a b ha hb he h
  exact hf.mix ha hb he (fun i => h.average (fun x => if v x = i then 1 else 0))

theorem project_mono (p : Dist S) (v : S → T) (h : Below μ ν) :
    Below (project p v μ) (project p v ν) := by
  intro f hf
  rw [project_av p v μ hf.ct,project_av p v ν hf.ct]
  exact h _ (image_convex v hf)

omit [Fintype S] [Fintype T] in
theorem pull_order (v : S → T) (h : Finer L K) : Finer (pull L v) (pull K v) := by
  intro f hf
  refine h (fun u => f (u ∘ v)) ⟨hf.ct.comp (continuous_pi fun _ => continuous_apply _),
    convex_Ici _,?_⟩
  intro u hu w hw a b ha hb he
  exact hf.cv.2 (x := u ∘ v) (y := w ∘ v) (fun i => hu (v i)) (fun i => hw (v i)) ha hb he

omit [Fintype S] [Fintype T] in
theorem pull_var (v : S → T) {G : Z → Rate T} (h : Varies G) :
    Varies fun z => pull (G z) v :=
  Varies.push_map (v := fun _ u => u ∘ v) @h
    (continuous_pi fun i => (continuous_apply (v i)).comp continuous_snd)

theorem gain_pull (L : Rate T) (v : S → T) (p : Dist S) :
    gain (pull L v) p = gain L (p.image v) := by
  simp only [gain,ridge,pull_apply,Dist.image_E,Function.comp_def]

theorem project_gain (r : Chan L b) (p : Dist S) (v : S → T) (μ : Trial S) :
    av μ (gain (pull L v)) = av (project p v μ) (gain L) := by
  rw [project_av _ _ _ r.gain_ct]
  exact congrArg (av μ) (funext fun q => gain_pull L v q)

variable {k : ℕ} {D E : Fin k → Rate T} {R : Routing k}

def deliver (R : Routing k) (v : Fin k → S → T) (D : Fin k → Rate T) (i : Fin k) :=
  pull (route R D i) (v i)

omit [Fintype S] [Fintype T] in
theorem deliver_chan (R : Routing k) (v : Fin k → S → T) (hb : 1 ≤ b)
    (h : ∀ i, Chan (D i) b) (j : Fin k) : Chan (deliver R v D j) b :=
  (route_chan R hb h j).lift_map _

omit [Fintype S] [Fintype T] in
theorem deliver_order (R : Routing k) (v : Fin k → S → T) (h : ∀ i, Finer (D i) (E i))
    (j : Fin k) : Finer (deliver R v D j) (deliver R v E j) :=
  pull_order _ (route_order R h j)

omit [Fintype S] [Fintype T] in
theorem deliver_var (R : Routing k) (v : Fin k → S → T) {G : Z → Fin k → Rate T}
    (h : ∀ i, Varies fun z => G z i) (j : Fin k) :
    Varies fun z => deliver R v (G z) j :=
  pull_var (G := fun z => route R (G z) j) (v j) (route_var (G := G) R h j)

def report (p : Dist S) (v : Fin k → S → T) (μ : Fin k → Trial S) (i : Fin k) :=
  project p (v i) (μ i)

theorem deliver_gain (hr : Symmetric R) (p : Dist S) (q : Fin k → Dist T) (v : Fin k → S → T)
    (μ : Fin k → Trial S) (h : ∀ j, Chan (D j) b) (hb : 1 ≤ b) :
    ∑ i, av (μ i) (gain (deliver R v D i)) =
      ∑ j, av (transposeLaws R q (report p v μ) j) (gain (D j)) := by
  simp only [deliver,fun i => project_gain (route_chan R hb h i) p (v i) (μ i)]
  exact route_gain hr q (report p v μ) h hb

theorem routed_bary (R : Routing k) (v : Fin k → S → T) (p : Dist S) (q : Fin k → Dist T)
    {μ : Fin k → Trial S} (h : ∀ j, Bary p (μ j)) (i : Fin k) :
    Bary (((R i).prod p).image (fun z => v z.1 z.2)) (transposeLaws R q (report p v μ) i) := by
  classical
  intro c
  rw [transposeLaws,lawSum_av _ _ _ (Dist.continuous_apply c)]
  simp only [report,fun j => (project_bary (h j) (v j) c)]
  exact ((R i).prod_E p (fun z => if v z.1 z.2 = c then 1 else 0)).symm
end
end Sockets

