module
public import Bethe.Palm

@[expose] public section
namespace Bethe.GW
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

/-- A representation of a half-tree. Its root with the distinguished
slot and its remaining marked branches are independent. Descendants
use the same distribution at every depth. -/
structure Branch {W : ℝ} (D : Data W) where
  H : Type
  [ms : MeasurableSpace H]
  ν : Measure H
  [prob : IsProbabilityMeasure ν]
  openAt : H ≃ᵐ Tip W × (ℕ → Bond W × H)
  law : MeasurePreserving openAt ν (D.palm.prod (copies ℕ (D.bonds.prod ν)))

attribute [instance] Branch.ms Branch.prob

namespace Branch
variable {W c : ℝ} {D : Data W} (B : Branch D)

abbrev Arm := Bond W × B.H
abbrev V := Site W × (ℕ → B.Arm)
abbrev Link := B.H × B.Arm

def tip (h : B.H) := (B.openAt h).1
def port (h : B.H) := slot (B.tip h)
def site (h : B.H) := root (B.tip h)
def limbs (h : B.H) := (B.openAt h).2
def close (t : Tip W) (z : ℕ → B.Arm) := B.openAt.symm (t,z)

def attach (h : B.H) (e : Bond W) (g : B.H) : B.V :=
  (B.site h,splice (B.port h) (e,g) (B.limbs h))
def own (v : B.V) (i : ℕ) := B.close (point i v.1) (v.2 ∘ skip i)
def move (v : B.V) (i : ℕ) := B.attach (v.2 i).2 (v.2 i).1 (B.own v i)
def back (v : B.V) (i : ℕ) := B.port (v.2 i).2

@[fun_prop] theorem mtip : Measurable B.tip := B.openAt.measurable.fst
@[fun_prop] theorem mport : Measurable B.port := mslot.comp B.mtip
@[fun_prop] theorem msite : Measurable B.site := mroot.comp B.mtip
@[fun_prop] theorem mlimbs : Measurable B.limbs := B.openAt.measurable.snd
@[fun_prop] theorem mlimb (i : ℕ) : Measurable (fun h => B.limbs h i) :=
  (measurable_pi_apply i).comp B.mlimbs
theorem mattach : Measurable (fun a : B.Link => B.attach a.1 a.2.1 a.2.2) := by
  refine (B.msite.comp measurable_fst).prodMk ?_
  exact meas_select (f:=fun a i => splice i a.2 (B.limbs a.1))
    (fun i => (msplice i).comp (measurable_snd.prodMk (B.mlimbs.comp measurable_fst)))
    (B.mport.comp measurable_fst)
@[fun_prop] theorem mown (i : ℕ) : Measurable (fun v => B.own v i) :=
  B.openAt.symm.measurable.comp (((mpoint i).comp measurable_fst).prodMk
    (Measurable.of_eval (fun j => (measurable_pi_apply (skip i j)).comp measurable_snd)))
@[fun_prop] theorem marm (i : ℕ) : Measurable (fun v : B.V => v.2 i) :=
  (measurable_pi_apply i).comp measurable_snd
@[fun_prop] theorem mback (i : ℕ) : Measurable (fun v => B.back v i) :=
  B.mport.comp (B.marm i).snd
@[fun_prop] theorem mmove (i : ℕ) : Measurable (fun v => B.move v i) :=
  B.mattach.comp ((B.marm i).snd.prodMk ((B.marm i).fst.prodMk (B.mown i)))

theorem port_lt (h : B.H) : B.port h < (B.site h).1 := slot_lt _

@[simp] theorem open_close (t : Tip W) (z : ℕ → B.Arm) : B.openAt (B.close t z) = (t,z) :=
  B.openAt.apply_symm_apply _
@[simp] theorem close_open (h : B.H) : B.close (B.tip h) (B.limbs h) = h :=
  B.openAt.symm_apply_apply _
@[simp] theorem tip_own (v : B.V) (i : ℕ) : B.tip (B.own v i) = point i v.1 := by
  simp [own, tip]
@[simp] theorem limbs_own (v : B.V) (i : ℕ) : B.limbs (B.own v i) = v.2 ∘ skip i := by
  simp [own,limbs]
@[simp] theorem port_own (v : B.V) (i : ℕ) : B.port (B.own v i) = i := by
  simp [port,slot,point]
theorem site_own {v : B.V} {i : ℕ} (hi : i < v.1.1) : B.site (B.own v i) = v.1 := by
  simp [site,root_point hi]

@[simp] theorem at_port (h : B.H) (e : Bond W) (g : B.H) :
    (B.attach h e g).2 (B.port h) = (e,g) := splice_hit ..
@[simp] theorem at_skip (h : B.H) (e : Bond W) (g : B.H) (j : ℕ) :
    (B.attach h e g).2 (skip (B.port h) j) = B.limbs h j := splice_miss ..

@[simp] theorem own_attach (h : B.H) (e : Bond W) (g : B.H) :
    B.own (B.attach h e g) (B.port h) = h := by
  have he : (B.attach h e g).2 ∘ skip (B.port h) = B.limbs h := funext (B.at_skip h e g)
  rw [own,he,show (B.attach h e g).1 = root (B.tip h) from rfl,port,point_root,close_open]

theorem attach_own {v : B.V} {i : ℕ} (hi : i < v.1.1) :
    B.attach (B.own v i) (v.2 i).1 (v.2 i).2 = v := by
  rw [attach,port_own,site_own _ hi,limbs_own,Prod.mk.eta,splice_restore]

@[simp] theorem move_attach (h : B.H) (e : Bond W) (g : B.H) :
    B.move (B.attach h e g) (B.port h) = B.attach g e h := by simp [move]
@[simp] theorem back_attach (h : B.H) (e : Bond W) (g : B.H) :
    B.back (B.attach h e g) (B.port h) = B.port g := by simp [back]

theorem involution {v : B.V} {i : ℕ} (hi : i < v.1.1) : B.move (B.move v i) (B.back v i) = v := by
  unfold back
  exact (B.move_attach (v.2 i).2 (v.2 i).1 (B.own v i)).trans (B.attach_own hi)

theorem twice (v : B.V) (i : ℕ) : B.back (B.move v i) (B.back v i) = i := by
  simp [move,back]
theorem opposite (v : B.V) (i : ℕ) : (B.move v i).2 (B.back v i) = ((v.2 i).1,B.own v i) :=
  B.at_port ..

end Branch
end
end Bethe.GW
