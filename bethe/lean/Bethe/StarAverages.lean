module
public import Bethe.GWFactors

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open GW Channel
variable {T : Tree} {c W : ℝ} {x : T.V → ℝ} {u : T.V → ℕ → ℝ}

structure InRange (T : Tree) (W : ℝ) (u : T.V → ℕ → ℝ) : Prop where
  meas : T.Messages u
  bounds : ∀ᵐ v ∂T.μ, ∀ i ∈ T.ports v, u v i ∈ Set.Icc (0:ℝ) W

theorem InRange.integrable (h : T.InRange W u) (hf : T.FiniteMean) :
    Integrable (T.star u) T.μ := by
  refine (hf.mul_const W).mono' (T.mstar h.meas).aestronglyMeasurable ?_
  filter_upwards [h.bounds] with v hv
  rw [Real.norm_eq_abs]
  exact T.star_bound fun i hi => (abs_of_nonneg (hv i hi).1).trans_le (hv i hi).2

theorem InRange.reverse (h : T.InRange W u) : T.InRange W (T.flip u) := by
  refine ⟨T.mflip h.meas,?_⟩
  filter_upwards [T.ae_move h.bounds] with v hv i hi
  exact hv i hi _ (T.incidence v i hi)

theorem InRange.transport (h : T.InRange W u) :
    (∫ v, T.star u v ∂T.μ) = ∫ v, T.star (T.flip u) v ∂T.μ := by
  let f v i := max (u v i) 0
  have he : T.star u =ᵐ[T.μ] T.star f := by
    filter_upwards [h.bounds] with v hv
    exact sum_congr rfl fun i hi => (max_eq_left (hv i hi).1).symm
  have hg : T.star (T.flip u) =ᵐ[T.μ] T.star (T.flip f) := by
    filter_upwards [h.reverse.bounds] with v hv
    exact sum_congr rfl fun i hi => (max_eq_left (hv i hi).1).symm
  rw [integral_congr_ae he,integral_congr_ae hg]
  exact T.transport_pos f (fun i => (h.meas i).sup measurable_const) (fun _ _ _ => le_max_right ..)

variable (T)

def charge (v : T.V) (i : ℕ) := log (1+T.w v i)
def inputLog (c : ℝ) (x : T.V → ℝ) (u : T.V → ℕ → ℝ) (v : T.V) (i : ℕ) :=
  contribution c (T.w v i) (x v) (T.flip u v i)
def pairTerm (c : ℝ) (u : T.V → ℕ → ℝ) (v : T.V) (i : ℕ) :=
  pairLog c (T.w v i) (u v i) (T.flip u v i)

variable {T}

theorem charge_in (hW : T.Bounded W) : T.InRange W T.charge := by
  refine ⟨fun i => (measurable_const.add (T.mw i)).log,Eventually.of_forall fun v i _ =>
    ⟨log_nonneg (le_add_of_nonneg_right (T.hw v i)),?_⟩⟩
  exact (log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg one_pos (T.hw v i))).trans
    (by rw [add_sub_cancel_left];exact hW.2.2 v i)

theorem BP.input_in (h : T.BP c x u) (hc : 0 < c) (hW : T.Bounded W)
    (hx : T.Trial c x) : T.InRange W (T.inputLog c x u) := by
  constructor
  · intro i
    have hm := T.mflip h.solved.meas i
    have hw := T.mw i
    have hs := hm.exp.div (hm.exp.add (measurable_const (a:=c)))
    exact (measurable_const.add ((hw.mul (measurable_const.sub hs)).div measurable_const)).log.add
      (hx.meas.mul ((((measurable_const.add hw).mul hm.exp).add measurable_const).div
        ((hm.exp.add measurable_const).add hw)).log)
  filter_upwards [T.ae_move h.nonneg] with v hv i hi
  have he := contribution_bound hc (T.hw v i) (hx.unit hc v) (hv i hi _ (T.incidence v i hi))
  exact ⟨he.1,he.2.trans (hW.2.2 v i)⟩

theorem BP.pair_in (h : T.BP c x u) (hc : 0 < c) (hW : T.Bounded W) :
    T.InRange W (T.pairTerm c u) := by
  constructor
  · intro i
    have hu := h.solved.meas i
    have hm := T.mflip h.solved.meas i
    have hw := T.mw i
    unfold pairTerm pairLog ℓ k
    fun_prop
  filter_upwards [h.nonneg,T.ae_move h.nonneg] with v hn hv i hi
  have he := pair_bound hc (T.hw v i) (hn i hi) (hv i hi _ (T.incidence v i hi))
  exact ⟨he.1,he.2.trans (hW.2.2 v i)⟩

end
end Bethe.Tree
