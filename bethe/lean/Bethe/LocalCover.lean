module
public import Bethe.GraphReindex

@[expose] public section
namespace Bethe.Graph
noncomputable section
open Finset Real Channel
open scoped Classical

/-- A finite cover by incidence maps. Every dart at an image vertex
has a unique lift at the given preimage. This keeps both ports of a loop.
No enumeration of the fibres, nor consistent orientation, is assumed. -/
structure Cover (H G : Graph) (m : ℕ) where
  vertex : H.V → G.V
  dart : H.Dart → G.Dart
  flip : ∀ z, dart (H.rev z) = G.rev (dart z)
  source : ∀ z, G.src (dart z) = vertex (H.src z)
  unique : ∀ v, ∀ d ∈ G.ports (vertex v), ∃! z, z ∈ H.ports v ∧ dart z = d
  sheets : ∀ i, Fintype.card {v // vertex v = i} = m

namespace Cover
variable {H G : Graph} {m : ℕ} (C : Cover H G m)

def enumerate : H.V ≃ G.V × Fin m :=
  (Equiv.sigmaFiberEquiv C.vertex).symm.trans
    (Equiv.sigmaEquivProdOfEquiv (fun i => Fintype.equivFinOfCardEq (C.sheets i)))

@[simp] theorem vertex_of (v : H.V) : (C.enumerate v).1 = C.vertex v := rfl

def edge (t : H.E) : G.E := (C.dart (t,true)).1

def front (t : H.E) (p : Bool) : H.Dart :=
  if (C.dart (t,true)).2 = p then (t,true) else (t,false)

theorem at_false (t : H.E) : C.dart (t,false) = G.rev (C.dart (t,true)) :=
  C.flip (t,true)

@[simp] theorem projected (t : H.E) (p : Bool) :
    C.dart (C.front t p) = (C.edge t,p) := by
  unfold front edge
  split
  next h => exact Prod.ext rfl h
  next h =>
    rw [at_false]
    exact Prod.ext rfl (by change (!(C.dart (t,true)).2) = p; cases p <;> simp_all)

theorem front_of (z : H.Dart) : C.front z.1 (C.dart z).2 = z := by
  obtain ⟨t,_|_⟩ := z
  · simp [front,at_false,rev]
  simp [front]

@[simp] theorem edge_of (z : H.Dart) : C.edge z.1 = (C.dart z).1 := by
  obtain ⟨t,_|_⟩ := z
  · rw [at_false];rfl
  rfl

@[simp] theorem first_component (t : H.E) (p : Bool) : (C.front t p).1 = t := by
  unfold front; split <;> rfl

@[simp] theorem origin (t : H.E) (p : Bool) :
    (C.enumerate (H.src (C.front t p))).1 = G.src (C.edge t,p) := by
  rw [vertex_of,← C.source,C.projected]

def tag (p : Bool) (t : H.E) : G.E × Fin m :=
  (C.edge t,(C.enumerate (H.src (C.front t p))).2)

theorem tag_bijective (p : Bool) : Function.Bijective (C.tag p) := by
  constructor
  · intro s t h
    obtain ⟨he,hk⟩ := Prod.mk.inj h
    have hu : H.src (C.front s p) = H.src (C.front t p) :=
      C.enumerate.injective (Prod.ext (by rw [origin,origin,he]) hk)
    have hd : (C.edge t,p) ∈ G.ports (C.vertex (H.src (C.front t p))) :=
      mem_ports.mpr (C.origin t p).symm
    have ht := (C.unique _ _ hd).unique
      (y₁:=C.front s p) (y₂:=C.front t p) ⟨mem_ports.mpr hu,by rw [projected,he]⟩
      ⟨self_port _,C.projected _ _⟩
    simpa only [first_component] using congrArg Prod.fst ht
  rintro ⟨e,k⟩
  let v := C.enumerate.symm (G.src (e,p),k)
  have hv : C.enumerate v = (G.src (e,p),k) := C.enumerate.apply_symm_apply _
  have hd : (e,p) ∈ G.ports (C.vertex v) := mem_ports.mpr (congrArg Prod.fst hv.symm)
  obtain ⟨z,⟨hz,hz'⟩,_⟩ := C.unique _ _ hd
  refine ⟨z.1,Prod.ext ?_ ?_⟩
  · change C.edge z.1 = e
    rw [edge_of,hz']
  have hf := C.front_of z
  rw [hz'] at hf
  change C.front z.1 p = z at hf
  change (C.enumerate (H.src (C.front z.1 p))).2 = k
  rw [hf,mem_ports.mp hz,hv]

def label (p : Bool) : H.E ≃ G.E × Fin m :=
  Equiv.ofBijective (C.tag p) (C.tag_bijective p)

theorem label_edge (p : Bool) (t : H.E) : (C.label p t).1 = C.edge t := rfl

theorem rev_label (p : Bool) (e : G.E) (i : Fin m) :
    C.edge ((C.label p).symm (e,i)) = e :=
  congrArg Prod.fst ((C.label p).apply_symm_apply (e,i))

def across (p : Bool) (e : G.E) (i : Fin m) :=
  (C.label (!p) ((C.label p).symm (e,i))).2

theorem across_label (p : Bool) (t : H.E) :
    C.across p (C.edge t) (C.label p t).2 = (C.label (!p) t).2 := by
  change (C.label (!p) ((C.label p).symm (C.label p t))).2 = _
  rw [Equiv.symm_apply_apply]

theorem across_back (p : Bool) (e : G.E) (i : Fin m) :
    C.across (!p) e (C.across p e i) = i := by
  have hh := C.across_label (!p) ((C.label p).symm (e,i))
  rw [rev_label,Bool.not_not,Equiv.apply_symm_apply] at hh
  exact hh

def permutations : G.Sheets m := fun e =>
  ⟨C.across true e,C.across false e,C.across_back true e,C.across_back false e⟩

variable [NeZero m]

theorem sorted_ends (t : H.E) :
    (G.lift C.permutations).left (C.label true t) = C.enumerate (H.src (C.front t true)) ∧
    (G.lift C.permutations).right (C.label true t) = C.enumerate (H.src (C.front t false)) :=
  ⟨Prod.ext (C.origin t true).symm rfl,Prod.ext (C.origin t false).symm (C.across_label true t)⟩

/-- Every m-sheeted cover is isomorphic over the base to a permutation lift. -/
def relabel : Reindex H (G.lift C.permutations) where
  v := C.enumerate
  e := C.label true
  ends := by
    intro t
    obtain ⟨h₁,h₂⟩ := C.sorted_ends t
    unfold link
    rw [h₁,h₂]
    cases h : (C.dart (t,true)).2 <;> simp [front,h]

end Cover
end
end Bethe.Graph
