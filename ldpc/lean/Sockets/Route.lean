module
public import Sockets.Edge

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {k : ℕ} {a b d t : ℝ} {K : Rate (Config Q k)}
  {L : Rate Q} {p q : Dist Q} {u : Fin k → Dist Q} {i j : Fin k}
  {μ ν : Fin k → Trial Q} {ρ σ : Trial Q} {X : Type} [TopologicalSpace X]

abbrev Routing (k : ℕ) := Fin k → Dist (Fin k)
def Symmetric (R : Routing k) := ∀ i j, R i j = R j i

def route (R : Routing k) (D : Fin k → Rate Q) (i : Fin k) : Rate Q :=
  fun f => (R i).E fun j => D j f

def lawSum {I : Type} [Fintype I] (p : Dist Q) (r : Dist I) (μ : I → Trial Q) :=
  lawOf p (fun f => r.E fun j => av (μ j) f)

def transposeLaws (R : Routing k) (p : Fin k → Dist Q) (μ : Fin k → Trial Q) (i : Fin k) :=
  lawSum (p i) (R i) μ

theorem lawSum_av {I : Type} [Fintype I] (p : Dist Q) (r : Dist I) (μ : I → Trial Q)
    {f : Dist Q → ℝ} (hf : Continuous f) :
    av (lawSum p r μ) f = r.E fun j => av (μ j) f := by
  apply av_lawOf p _ hf
  constructor
  · intro f g hf hg
    simp only [fun j => av_add (μ j) hf hg,r.add]
  · intro c f hf
    simp only [av_left,r.left]
  · intro f g hf hg h
    exact r.mono fun _ => av_mono _ hf hg h
  simp [av_const,r.const]

theorem lawSum_ct {I : Type} [Fintype I] (p : Dist Q) (r : Dist I)
    {F : X → I → Trial Q} (h : ∀ i, Continuous fun x => F x i) :
    Continuous fun x => lawSum p r (F x) := by
  refine law_ct fun f hf => ?_
  simp only [lawSum_av _ _ _ hf]
  exact Dist.continuous_E continuous_const fun j => (av_ct hf).comp (h j)

variable {D E : Fin k → Rate Q} {R : Routing k}

omit [Fintype Q] in
theorem route_eq (R : Routing k) (D : Fin k → Rate Q) (i : Fin k) :
    route R D i = ∑ j, R i j • D j := by
  ext f
  simp only [route,Dist.E,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

omit [Fintype Q] in
theorem route_chan (R : Routing k) (hb : 1 ≤ b) (h : ∀ i, Chan (D i) b) (i : Fin k) :
    Chan (route R D i) b := by
  constructor
  · rw [route_eq]
    exact valid_sum _ hb fun j _ => (h j).scale ((R i).nn j)
  · change (R i).E (fun j => mass (D j)) = 1
    simp [fun j => (h j).unit,Dist.const]
  intro c
  simp [route,fun j => (h j).coord c,Dist.const]

omit [Fintype Q] in
theorem route_var (R : Routing k) {G : X → Fin k → Rate Q}
    (h : ∀ j, Varies fun x => G x j) (i : Fin k) : Varies fun x => route R (G x) i := by
  intro A _ e f he hf
  exact Dist.continuous_E continuous_const fun j => h j he hf

omit [Fintype Q] in
theorem route_order (R : Routing k) (h : ∀ i, Finer (D i) (E i)) (i : Fin k) :
    Finer (route R D i) (route R E i) := fun f hf => (R i).mono fun j => h j f hf

theorem route_sum (hr : Symmetric R) (F : Fin k → Fin k → ℝ) :
    ∑ i, (R i).E (F i) = ∑ j, (R j).E (fun i => F i j) := by
  unfold Dist.E
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [hr i j]

theorem route_gain (hr : Symmetric R) (p : Fin k → Dist Q) (μ : Fin k → Trial Q)
    (h : ∀ j, Chan (D j) b) (hb : 1 ≤ b) :
    ∑ i, av (μ i) (gain (route R D i)) = ∑ j, av (transposeLaws R p μ j) (gain (D j)) := by
  have he (i) : av (μ i) (gain (route R D i)) =
      (R i).E fun j => av (μ i) (gain (D j)) := by
    simp only [(route_chan R hb h i).gain_av,route,fun j => (h j).gain_av]
  simp only [he,transposeLaws,fun j => lawSum_av (p j) (R j) μ (h j).gain_ct]
  exact route_sum hr (fun i j => av (μ i) (gain (D j)))

theorem transpose_mono (R : Routing k) (p : Fin k → Dist Q) (h : Ordered μ ν) :
    Ordered (transposeLaws R p μ) (transposeLaws R p ν) := by
  intro i f hf
  rw [transposeLaws,transposeLaws,lawSum_av _ _ _ hf.ct,lawSum_av _ _ _ hf.ct]
  exact (R i).mono fun j => h j f hf
end
end Sockets

