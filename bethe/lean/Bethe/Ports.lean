module
public import Bethe.Odds

@[expose] public section
namespace Bethe.Graph
noncomputable section
open Finset Real
open scoped Classical

variable (G : Graph)

abbrev Dart := G.E × Bool
def src (z : G.Dart) := if z.2 then G.left z.1 else G.right z.1
def dst (z : G.Dart) := if z.2 then G.right z.1 else G.left z.1
def ports (v : G.V) := univ.filter (fun z => G.src z = v)
def rev (z : G.Dart) : G.Dart := (z.1,!z.2)
def star (v : G.V) (f : G.Dart → ℝ) := ∑ z ∈ G.ports v, f z
def children (z : G.Dart) := (G.ports (G.src z)).erase z

variable {G} {z y : G.Dart} {v : G.V} {e : G.E}

@[simp] theorem src_left (e : G.E) : G.src (e,true) = G.left e := rfl
@[simp] theorem src_right (e : G.E) : G.src (e,false) = G.right e := rfl
@[simp] theorem dst_left (e : G.E) : G.dst (e,true) = G.right e := rfl
@[simp] theorem dst_right (e : G.E) : G.dst (e,false) = G.left e := rfl
@[simp] theorem src_rev (z : G.Dart) : G.src (G.rev z) = G.dst z := by obtain ⟨e,_|_⟩ := z <;> rfl
@[simp] theorem dst_rev (z : G.Dart) : G.dst (G.rev z) = G.src z := by obtain ⟨e,_|_⟩ := z <;> rfl
@[simp] theorem fst_rev (z : G.Dart) : (G.rev z).1 = z.1 := rfl
@[simp] theorem rev_rev (z : G.Dart) : G.rev (G.rev z) = z := by simp [rev]
@[simp] theorem mem_ports : z ∈ G.ports v ↔ G.src z = v := by simp [ports]
@[simp] theorem mem_children : y ∈ G.children z ↔ y ≠ z ∧ G.src y = G.src z := by simp [children]
@[simp] theorem self_port (z : G.Dart) : z ∈ G.ports (G.src z) := mem_ports.mpr rfl
theorem dart_link (G : Graph) (z : G.Dart) : G.link z.1 (G.src z) (G.dst z) := by
  obtain ⟨e,_|_⟩ := z
  · exact Or.inr ⟨rfl,rfl⟩
  exact Or.inl ⟨rfl,rfl⟩

theorem star_split (v : G.V) (f : G.Dart → ℝ) : G.star v f = ∑ e,
    ((if G.left e = v then f (e,true) else 0) + (if G.right e = v then f (e,false) else 0)) := by
  unfold star ports
  rw [sum_filter,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,src_left,src_right]
  exact sum_congr rfl fun e _ => by congr 2

theorem star_erase (G : Graph) (z : G.Dart) (f : G.Dart → ℝ) :
    (∑ j ∈ G.children z, f j) + f z = G.star (G.src z) f :=
  sum_erase_add _ _ (self_port z)

theorem port_card (G : Graph) (v : G.V) : (G.ports v).card = G.degree v := by
  rw [ports,card_filter,degree,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,src_left,src_right,inc]
  exact sum_congr rfl fun e _ => by congr 2

theorem star_sum (G : Graph) (f : G.Dart → ℝ) :
    (∑ v, G.star v f) = ∑ z, f z := by
  unfold star ports
  exact Finset.sum_fiberwise univ G.src f

def reversePerm (G : Graph) : Equiv.Perm G.Dart := ⟨G.rev,G.rev,rev_rev,rev_rev⟩

theorem star_reverse (G : Graph) (f : G.Dart → ℝ) :
    (∑ v, G.star v (fun z => f (G.rev z))) = ∑ z, f z := by
  rw [star_sum];exact Equiv.sum_comp G.reversePerm f

theorem child_edge {G : Graph} {z y : G.Dart} (h : y ∈ G.children z)
    (h1 : G.src z ≠ G.dst z) : y.1 ≠ z.1 := by
  obtain ⟨a,b⟩ := mem_children.mp h
  obtain ⟨e,i⟩ := z
  obtain ⟨f,j⟩ := y
  intro he;change f=e at he;subst f
  cases i <;> cases j <;> simp_all

end
end Bethe.Graph
