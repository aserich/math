module
public import Sockets.Mix

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {k : ℕ} {a b d t : ℝ} {K : Rate (Config Q k)}
  {L : Rate Q} {p q : Dist Q} {u : Fin k → Dist Q} {i j : Fin k}
  {μ ν : Fin k → Trial Q} {ρ σ : Trial Q} {X : Type} [TopologicalSpace X]

def edge (K : Rate (Config Q k)) (u : Fin k → Dist Q) := gain K (joint u)
def testAt (K : Rate (Config Q k)) (u : Fin k → Dist Q) (i : Fin k) : Rate Q :=
  push K (fun W => slice W u i)

def inputs (μ : Fin k → Trial Q) := tensor fun i => av (μ i)
def H (K : Rate (Config Q k)) (μ : Fin k → Trial Q) := inputs μ (edge K)
def message (K : Rate (Config Q k)) (μ : Fin k → Trial Q) (i : Fin k) :=
  pool (inputs μ) fun u => testAt K u i

theorem edge_ct (l : Regular K) : Continuous (edge K) := l.gain_ct.comp joint_ct

theorem testAt_ct (u : Fin k → Dist Q) (i : Fin k) :
    Continuous fun W : Config Q k → ℝ => slice W u i :=
  (slice_ct i).comp (continuous_id.prodMk continuous_const)

theorem testAt_var (l : Regular K) (i : Fin k) :
    Varies fun u => testAt K u i := by
  intro A _ e f he hf
  exact l.vary (f := fun z W => f z (slice W (e z) i))
    (hf.comp (continuous_fst.prodMk ((slice_ct i).comp
      (continuous_snd.prodMk (he.comp continuous_fst)))))

theorem testAt_chan (l : Chan K b) (u : Fin k → Dist Q) (i : Fin k) :
    Chan (testAt K u i) b :=
  ⟨⟨l.push_map (testAt_ct u i),l.ge,Supports.push_map l.supp (testAt_ct u i)
    fun _ hw => slice_mem hw u i⟩,l.unit,fun c =>
    l.mean_lik (joint (Function.update u i (atom c)))⟩

theorem testAt_gain (K : Rate (Config Q k)) (u : Fin k → Dist Q) (i : Fin k) (p : Dist Q) :
    edge K (Function.update u i p) = gain (testAt K u i) p := by
  change K (fun W => phi (multi W (Function.update u i p))) = _
  simp only [multi_update]
  rfl

theorem inputs_mean (μ : Fin k → Trial Q) : Mean (inputs μ) :=
  tensor_mean fun _ => av_mean _

theorem inputs_var : Varies (fun μ : Fin k → Trial Q => inputs μ) := by
  intro A _ e f he hf
  exact vary_tensor (G := fun μ : Fin k → Trial Q => fun i => av (μ i))
    (fun i {_} _ {_} {_} hm hv => av_vary ((continuous_apply i).comp hm) hv) he hf

theorem H_ct (l : Regular K) : Continuous (H K) :=
  Varies.ct (inputs_var (Q := Q) (k := k)) (edge_ct l)

theorem message_chan (l : Chan K b) (μ : Fin k → Trial Q) (i : Fin k) :
    Chan (message K μ i) b :=
  pool_chan (inputs_mean μ) (testAt_var l.toRegular i) l.ge (fun u => testAt_chan l u i)

theorem message_var (l : Regular K) (i : Fin k) : Varies fun μ => message K μ i := by
  have v : Varies fun u => testAt K u i := testAt_var l i
  intro A _ e f he hf
  exact inputs_var (Q := Q) (k := k) he (f := fun z u => testAt K u i (f z))
    (v (a := Prod.snd) (f := fun z => f z.1) continuous_snd
      (hf.comp (continuous_fst.fst.prodMk continuous_snd)))

theorem message_gain (l : Chan K b) (μ : Fin k → Trial Q) (i : Fin k) (ρ : Trial Q) :
    av ρ (gain (message K μ i)) =
      inputs μ fun u => av ρ (fun p => edge K (Function.update u i p)) := by
  simp only [testAt_gain]
  exact pool_gain (inputs_mean μ) (testAt_var l.toRegular i)
    (fun u => (testAt_chan l u i).toRegular) ρ

theorem message_self (l : Chan K b) (μ : Fin k → Trial Q) (i : Fin k) :
    av (μ i) (gain (message K μ i)) = H K μ := by
  rw [message_gain l]
  exact tensor_resample (D := fun i => av (μ i)) (fun _ => av_mean _) (edge_ct l.toRegular) i

theorem H_bounds (l : Chan K b) {C : ℝ} (hc : ∀ x ∈ Set.Icc 0 b, phi x ≤ C)
    (μ : Fin k → Trial Q) : H K μ ∈ Set.Icc 0 C := by
  refine ⟨(inputs_mean μ).pos (edge_ct l.toRegular) (fun u _ => l.gain_nn _),?_⟩
  exact ((inputs_mean μ).mono (edge_ct l.toRegular) continuous_const
    (fun u => l.gain_le hc _)).trans_eq ((inputs_mean μ).const _)

theorem message_mono (l : Chan K b) (h : ∀ j, Below (μ j) (ν j)) (i : Fin k) :
    Finer (message K μ i) (message K ν i) := by
  intro f hf
  have hx (ρ : Fin k → Trial Q) : message K ρ i f =
      K (fun W => inputs ρ fun u => f (slice W u i)) :=
    (inputs_mean ρ).flip l.toRegular (f := fun u W => f (slice W u i))
      (hf.ct.comp ((slice_ct i).comp continuous_swap))
  rw [hx,hx]
  have hc' (ρ : Fin k → Trial Q) : Continuous fun W => inputs ρ fun u => f (slice W u i) :=
    (inputs_mean ρ).vary (f := fun W u => f (slice W u i)) (hf.ct.comp (slice_ct i))
  refine Supports.le l.supp l.toRules (hc' μ) (hc' ν) ?_
  intro W hw
  exact tensor_le (D := fun j => av (μ j)) (E := fun j => av (ν j))
    (fun j => av_mean (μ j)) (fun j => av_mean (ν j)) (g := fun u => f (slice W u i))
    (hf.ct.comp (slice_u W i)) (fun j u => h j _ (c_slice hw u j i hf))

end
end Sockets

