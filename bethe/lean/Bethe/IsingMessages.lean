module
public import Bethe.IsingEdge
public import Bethe.Largest

@[expose] public section
namespace Bethe.Ising
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T : Tree} {W : ℝ} {x : T.V → ℝ} {u m : T.V → ℕ → ℝ}

def convertMsg (u : T.V → ℕ → ℝ) (v : T.V) (i : ℕ) := magnet (u v i)
def invertMsg (m : T.V → ℕ → ℝ) (v : T.V) (i : ℕ) := 2 * artanh (m v i)
def update (T : Tree) (m : T.V → ℕ → ℝ) (v : T.V) (i : ℕ) :=
  tanh (T.b v / 2 + ∑ j ∈ (T.ports v).erase i, artanh (tau (T.w v j) * T.flip m v j))

structure Solution (T : Tree) (m : T.V → ℕ → ℝ) : Prop where
  meas : T.Messages m
  nonneg : T.Nonneg m
  eqn : ∀ᵐ v ∂T.μ, ∀ i ∈ T.ports v, m v i = update T m v i

theorem update_eq (T : Tree) (u : T.V → ℕ → ℝ) (v : T.V) (i : ℕ) :
    update T (convertMsg u) v i = magnet (T.update 1 T.b u v i) := by
  unfold update Tree.update Tree.receive magnet
  rw [add_div,Finset.sum_div]
  exact congrArg tanh (congrArg (T.b v / 2 + ·)
    (sum_congr rfl fun j _ => response (T.hw v j) (T.flip u v j)))

theorem solution_of_bp (h : T.BP 1 x u) : Solution T (convertMsg u) := by
  constructor
  · intro i
    have hu := h.solved.meas i
    simp only [convertMsg,half]
    fun_prop
  · filter_upwards [h.nonneg] with v hv i hi
    exact magnet_nn (hv i hi)
  filter_upwards [h.solved.eqn] with v hv i hi
  rw [update_eq,convertMsg,hv i hi]

theorem Solution.range (h : Solution T m) :
    ∀ᵐ v ∂T.μ, ∀ i ∈ T.ports v, convertMsg (invertMsg m) v i = m v i := by
  filter_upwards [h.eqn] with v hv i hi
  unfold convertMsg invertMsg magnet
  rw [hv i hi,update,artanh_tanh]
  ring_nf

theorem Solution.solves (h : Solution T m) :
    T.Solves 1 T.b (invertMsg m) := by
  constructor
  · intro i
    have hm := h.meas i
    unfold invertMsg artanh
    fun_prop
  filter_upwards [h.range,h.eqn,T.ae_move h.range] with v hr he ha i hi
  apply magnet_mono.injective
  change convertMsg (invertMsg m) v i = _
  rw [hr i hi,he i hi,← update_eq]
  unfold update
  apply congrArg tanh
  apply congrArg (T.b v / 2 + ·)
  apply sum_congr rfl
  intro j hj
  have hp := (mem_erase.mp hj).2
  unfold Tree.flip
  rw [ha j hp _ (T.incidence v j hp)]

theorem largest (hx : T.Greatest 1 x) (hW : T.Bounded W) :
    Solution T (convertMsg (T.msg 1 x)) ∧ ∀ m, Solution T m → T.Below m (convertMsg (T.msg 1 x)) := by
  refine ⟨solution_of_bp (hx.bp one_pos hW),?_⟩
  intro m hm
  filter_upwards [hm.range,hx.largest one_pos le_rfl hW hm.solves] with v hv hh i hi
  rw [← hv i hi]
  exact magnet_mono.monotone (hh i hi)

end
end Bethe.Ising
