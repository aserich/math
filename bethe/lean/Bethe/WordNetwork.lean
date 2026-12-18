module
public import Bethe.WordReroot
public import Bethe.RawEquivalent

@[expose] public section
namespace Bethe.Tree.Numbering
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {T : Tree} {v : T.V} {l t s : List ℕ} {i j k : ℕ}


def read (T : Tree) (v : T.V) (f : T.V → ℕ → ℝ) (i j : ℕ) :=
  f (T.arrival v (idx.symm i)) (Function.invFun (idx ∘ step T v (idx.symm i)) j)

theorem read_idx (f : T.V → ℕ → ℝ) (v : T.V) (l : List ℕ) (i : ℕ) :
    read T v f (idx l) (idx (step T v l i)) = f (T.arrival v l) i := by
  rw [read,Equiv.symm_apply_apply]
  exact congrArg (f (T.arrival v l)) (Function.leftInverse_invFun
    (idx.injective.comp (port_inj T v l)) i)

theorem mrow (T : Tree) (l : List ℕ) : Measurable fun v => row T v l := by
  refine Measurable.ite (T.mvisits l) ?_ measurable_const
  exact meas_discrete (fun s : Finset ℕ × List ℕ =>
    s.1.image (fun i => idx (if avoids i s.2 then l++[i] else l.dropLast)))
    ((T.mp.comp (T.marrival l)).prodMk (T.mitinerary l))

theorem mread {f : T.V → ℕ → ℝ} (hf : T.Messages f) (i j : ℕ) :
    Measurable fun v => read T v f i j := by
  let l := idx.symm i
  exact meas_select (f:=fun v k => f (T.arrival v l) k)
    (fun k => (hf k).comp (T.marrival l)) (meas_discrete (fun s : List ℕ =>
      Function.invFun (fun k => idx (if avoids k s then l++[k] else l.dropLast)) j)
      (T.mitinerary l))

theorem read_symm (hj : j ∈ neighbors T v i) : read T v T.w i j = read T v T.w j i := by
  obtain ⟨l,rfl⟩ := idx.surjective i
  rw [near] at hj
  obtain ⟨hl,k,hk,rfl⟩ := see hj
  obtain ⟨_,he,hb⟩ := step_laws hl hk
  have hh := read_idx T.w v (step T v l k) (T.back (T.arrival v l) k)
  rw [hb,he,T.same _ _ hk] at hh
  rw [read_idx,hh]

structure Data (T : Tree) (c W : ℝ) where
  bound : T.Bounded W
  x : T.V → ℝ
  trial : T.Trial c x
  u : T.V → ℕ → ℝ
  msg : T.Messages u

namespace Data
variable (A : Data T c W)

/-- Canonical ordinary rooted tree, also recording random auxiliary
marks and messages. The root is the empty word. -/
def net (v : T.V) : Net c W where
  near := neighbors T v
  b i := T.b (T.arrival v (idx.symm i))
  w := read T v T.w
  x i := A.x (T.arrival v (idx.symm i))
  u := read T v A.u
  sym i j h := by simpa only [neighbors,Equiv.apply_symm_apply] using symmetric (l:=idx.symm i) h
  forest := acyclic T v
  flip _ _ := read_symm
  hb _ := ⟨T.hb _,A.bound.2.1 _⟩
  hw _ _ := ⟨T.hw _ _,A.bound.2.2 _ _⟩
  hx _ := A.trial.ok _

def root (v : T.V) : Net.Root c W := (A.net v,idx [])

theorem mnet : Measurable A.net := by
  apply Net.measurable
  exact (measurable_pi_iff.mpr (fun i => mrow T (idx.symm i))).prodMk
    ((measurable_pi_iff.mpr (fun i => T.mb.comp (T.marrival (idx.symm i)))).prodMk
    ((measurable_pi_iff.mpr (fun i => measurable_pi_iff.mpr (mread (T:=T) T.mw i))).prodMk
    ((measurable_pi_iff.mpr (fun i => A.trial.meas.comp (T.marrival (idx.symm i)))).prodMk
    (measurable_pi_iff.mpr (fun i => measurable_pi_iff.mpr (mread A.msg i))))))

theorem mroot : Measurable A.root := A.mnet.prodMk measurable_const

@[simp] theorem near_idx (v : T.V) (l : List ℕ) : (A.net v).near (idx l) = row T v l :=
  near T v l

@[simp] theorem b_idx (v : T.V) (l : List ℕ) : (A.net v).b (idx l) = T.b (T.arrival v l) :=
  by simp [net]
@[simp] theorem x_idx (v : T.V) (l : List ℕ) : (A.net v).x (idx l) = A.x (T.arrival v l) :=
  by simp [net]
theorem w_idx (v : T.V) (l : List ℕ) (i : ℕ) :
    (A.net v).w (idx l) (idx (step T v l i)) = T.w (T.arrival v l) i := read_idx T.w v l i
theorem u_idx (v : T.V) (l : List ℕ) (i : ℕ) :
    (A.net v).u (idx l) (idx (step T v l i)) = A.u (T.arrival v l) i := read_idx A.u v l i

end Data
end
end Bethe.Tree.Numbering
