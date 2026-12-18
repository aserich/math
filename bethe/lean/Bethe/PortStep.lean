module
public import Bethe.PortRank

@[expose] public section
namespace Bethe.Net
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}

variable {z y : Hue}

def ports (a : Net c W) (z : Hue) (i : ℕ) := (a.near i).image (a.rank z i)
theorem port (z : Hue) (hj : j ∈ a.near i) : a.rank z i j ∈ a.ports z i := mem_image_of_mem _ hj

def pick (i : ℕ) (s : Finset ℕ) := if h : s.Nonempty then s.min' h else i
def step (a : Net c W) (z : Hue) (i p : ℕ) :=
  pick i ((a.near i).filter fun j => a.rank z i j = p)
def back (a : Net c W) (z : Hue) (i p : ℕ) :=
  if p ∈ a.ports z i then a.rank z (a.step z i p) i else 0
def weight (a : Net c W) (z : Hue) (i p : ℕ) :=
  if p ∈ a.ports z i then a.w i (a.step z i p) else 0

theorem step_rank (z : Hue) (hj : j ∈ a.near i) :
    a.step z i (a.rank z i j) = j := by
  have he : ((a.near i).filter fun k => a.rank z i k = a.rank z i j) = {j} := by
    ext k
    rw [mem_filter,mem_singleton]
    exact ⟨fun h => a.rank_inj z i h.1 hj h.2,by rintro rfl;exact ⟨hj,rfl⟩⟩
  simp [step,he,pick]

theorem back_rank (z : Hue) (hj : j ∈ a.near i) :
    a.back z i (a.rank z i j) = a.rank z j i := by
  rw [back,ite_eq_left (port z hj),step_rank z hj]

theorem weight_rank (z : Hue) (hj : j ∈ a.near i) :
    a.weight z i (a.rank z i j) = a.w i j := by
  rw [weight,ite_eq_left (port z hj),step_rank z hj]

theorem step_out (hp : p ∉ a.ports z i) : a.step z i p = i := by
  have he : ((a.near i).filter fun j => a.rank z i j = p) = ∅ := by
    ext j
    rw [mem_filter,iff_false_intro (notMem_empty _),iff_false]
    exact fun h => hp (mem_image.mpr ⟨_,h.1,h.2⟩)
  simp [step,he,pick]

theorem mports (i : ℕ) : Measurable fun v : Net c W × Hue => v.1.ports v.2 i := by
  apply measurable_finset_iff.mpr
  intro p
  apply measurableSet_setOfPred.mp
  simp only [ports,mem_image,Set.ofPred_exists]
  exact MeasurableSet.iUnion fun j =>
    ((measurableSet_mem_finset j).preimage ((mnear i).comp measurable_fst)).inter
      (measurableSet_eq_fun (mrank i j) measurable_const)

theorem mstep (i p : ℕ) : Measurable fun v : Net c W × Hue => v.1.step v.2 i p :=
  by
    apply meas_discrete (pick i)
    apply measurable_finset_iff.mpr
    intro j
    apply measurableSet_setOfPred.mp
    simp only [mem_filter]
    exact ((measurableSet_mem_finset j).preimage ((mnear i).comp measurable_fst)).inter
      (measurableSet_eq_fun (mrank i j) measurable_const)

theorem mback (i p : ℕ) : Measurable fun v : Net c W × Hue => v.1.back v.2 i p :=
  Measurable.ite ((measurableSet_mem_finset p).preimage (mports i))
    (meas_select (f:=fun v j => v.1.rank v.2 j i) (fun j => mrank j i) (mstep i p))
    measurable_const

theorem mweight (i p : ℕ) : Measurable fun v : Net c W × Hue => v.1.weight v.2 i p :=
  Measurable.ite ((measurableSet_mem_finset p).preimage (mports i))
    (meas_select (f:=fun v j => v.1.w i j) (fun j => (mw i j).comp measurable_fst) (mstep i p))
    measurable_const

namespace Iso
variable (E : Iso a b) (hz : Function.Injective z) (hy : Function.Injective y)
  (h : ∀ t ∈ E.dom, z t = y (E.e t))
include hz hy h

theorem port_eq (hi : i ∈ E.dom) : a.ports z i = b.ports y (E.e i) := by
  rw [ports,ports,← E.adj i hi,image_image]
  exact image_congr fun j hj => E.ranks hz hy h hi (E.closed _ hi _ hj)

theorem match_port (hi : i ∈ E.dom) (p : ℕ) :
    a.step z i p ∈ E.dom ∧ E.e (a.step z i p) = b.step y (E.e i) p ∧
    a.back z i p = b.back y (E.e i) p ∧ a.weight z i p = b.weight y (E.e i) p := by
  have hport := E.port_eq hz hy h hi
  by_cases hp : p ∈ a.ports z i
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    have hm := E.closed _ hi _ hj
    have hn := (E.edge hi hm).mpr hj
    rw [step_rank z hj,back_rank z hj,weight_rank z hj,E.ranks hz hy h hi hm,step_rank y hn,
      back_rank y hn,weight_rank y hn]
    exact ⟨hm,rfl,E.ranks hz hy h hm hi,E.weight i hi j hj⟩
  have hn : p ∉ b.ports y (E.e i) := hport ▸ hp
  rw [step_out hp,step_out hn,back,back,Net.weight,Net.weight,ite_eq_right hp,ite_eq_right hn,
    ite_eq_right hp,ite_eq_right hn]
  exact ⟨hi,rfl,rfl,rfl⟩

end Iso
end
end Bethe.Net
