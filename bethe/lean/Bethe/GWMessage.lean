module
public import Bethe.Distributional

@[expose] public section
namespace Bethe.GW.Branch
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {W c : ℝ} {D : Data W} (B : Branch D)

variable (F : B.H → ℝ)

def entry (a : B.Arm) : Input W := (a.1.1,F a.2)
def row (z : ℕ → B.Arm) : Inputs W := B.entry F ∘ z
def rule (c : ℝ) (h : B.H) := update c (B.tip h) (B.row F (B.limbs h))
def outgoing (v : B.V) (i : ℕ) := F (B.own v i)

/-- A representation of a message process consistent at the root of
an independent half-tree. -/
structure Process (c : ℝ) : Prop where
  meas : Measurable F
  nn : ∀ h, 0 ≤ F h
  recurses : F =ᵐ[B.ν] B.rule F c

variable {B F}

namespace Process
variable (h : B.Process F c)
include h

theorem rule_m : Measurable (B.rule F c) :=
  (update_m c).comp (B.mtip.prodMk (Measurable.of_eval fun i =>
    (B.mlimb i).fst.fst.prodMk (h.meas.comp (B.mlimb i).snd)))

omit h in
def law (h : B.Process F c) : Law where
  μ := B.ν.map F
  prob := ⟨by rw [Measure.map_apply h.meas MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  nonneg := (ae_map_iff h.meas.aemeasurable (measurableSet_le measurable_const measurable_id)).mpr
    (Eventually.of_forall h.nn)

theorem outputs : MeasurePreserving F B.ν h.law.μ := ⟨h.meas,rfl⟩

theorem sample : MeasurePreserving (B.entry F) B.armLaw (D.weights.prod h.law.μ) :=
  (measurePreserving_fst (μ:=D.weights) (ν:=Labels.unitLaw)).prod h.outputs

theorem iid : MeasurePreserving (B.row F) B.grove (D.inputs h.law) :=
  run h.sample ℕ

theorem sites : MeasurePreserving (fun v : B.V => (v.1,B.row F v.2)) B.vertices
    (D.receivers h.law) := (MeasurePreserving.id D.sites).prod h.iid

theorem pair : MeasurePreserving (fun a : B.Link => (F a.1,a.2.1.1,F a.2.2))
    B.edges (D.pairLaw h.law) := h.outputs.prod h.sample

variable [D.Positive]

theorem children :
    MeasurePreserving (fun x => (B.tip x,B.row F (B.limbs x))) B.ν (D.senders h.law) :=
  ((MeasurePreserving.id D.palm).prod h.iid).comp B.law

theorem fixed : D.R c h.law = h.law.μ := by
  rw [Data.R,← h.children.map_eq,Measure.map_map (update_m c) h.children.measurable]
  exact Measure.map_congr h.recurses.symm

end Process

variable [D.Positive] (B F)

@[simp] theorem incoming (v : B.V) (i : ℕ) : B.tree.flip (B.outgoing F) v i = F (v.2 i).2 :=
  congrArg F (B.own_attach (v.2 i).2 (v.2 i).1 (B.own v i))

theorem receive (c : ℝ) (v : B.V) (i : ℕ) :
    B.tree.receive c (B.outgoing F) v i = g c (B.row F v.2 i).1 (B.row F v.2 i).2 := by
  rw [Tree.receive,B.incoming];rfl

theorem update_at {v : B.V} {i : ℕ} (hi : i ∈ B.tree.ports v) (c : ℝ) :
    B.tree.update c B.tree.b (B.outgoing F) v i = B.rule F c (B.own v i) := by
  have he : root (B.tip (B.own v i)) = v.1 := B.site_own (mem_range.mp hi)
  change v.1.2.val + (∑ j ∈ (range v.1.1).erase i, B.tree.receive c (B.outgoing F) v j) = _
  rw [sum_skip (mem_range.mp hi),rule,update,he,tip_own,limbs_own]
  exact congrArg (v.1.2.val + ·) (sum_congr rfl fun j _ => B.receive F c v (skip i j))

variable {B F}

theorem Process.solves (h : B.Process F c) :
    B.tree.Solves c B.tree.b (B.outgoing F) := by
  have he : ∀ᵐ a ∂B.edges, F a.1 = B.rule F c a.1 :=
    measurePreserving_fst.quasiMeasurePreserving.ae h.recurses
  refine ⟨fun i => h.meas.comp (B.mown i),?_⟩
  filter_upwards [B.to_vertices he] with v hv i hi
  exact (hv i hi).trans (B.update_at F hi c).symm

end
end Bethe.GW.Branch
