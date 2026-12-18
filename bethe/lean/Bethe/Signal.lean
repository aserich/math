module
public import Bethe.Matching
public import Bethe.Lift

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

namespace Graph
variable {G : Graph} {A B F : Finset G.E} {e f : G.E} {v u z : G.V}
  {S T : Finset G.V} {r s d g : ℕ}


def together (e f : G.E) := ∃ v, G.touch e v ∧ G.touch f v
def around (e : G.E) (s : ℕ) := region (together (G:=G)) e s
@[simp] theorem around_iff : f ∈ around e s ↔ Near together e s f := mem_region
theorem around_refl (e : G.E) (s : ℕ) : e ∈ around e s := around_iff.mpr (.self _)
theorem around_grow {k : ℕ} (h : r+s ≤ k) (he : f ∈ around e r) :
    around f s ⊆ around e k := fun _ hg => around_iff.mpr
      (((around_iff.mp he).trans (around_iff.mp hg)).mono h)
theorem around_step {i : G.E} (he : f ∈ around e r) (ht : G.touch f v) (hu : G.touch i v) :
    i ∈ around e (r+1) :=
  around_iff.mpr ((around_iff.mp he).hop ⟨_,ht,hu⟩)
end Graph

namespace Model
open Graph Tree.Ink
variable {G : Graph} (M : Model G) {v u : G.V} {e f j : G.E} {a b : G.Dart}
    {r k l s : ℕ} {X Y X' Y' : M.unroll.Ink} {Q : Palette}


def signal (X : M.unroll.Ink) (r : ℕ) (e : G.E) := X.face r (G.left e) (number (e,true))

def shade (X : M.unroll.Ink) (e : G.E) := X.edge (G.left e) (number (e,true))

theorem signal_def (X : M.unroll.Ink) (r : ℕ) (e : G.E) :
    M.signal X r e = number (M.shade X e,min (X.node r (G.left e)) (X.node r (G.right e)),
      max (X.node r (G.left e)) (X.node r (G.right e))) := by
  change number (_,min _ (X.node r (G.stepTo (G.left e) (number (e,true)))),
    max _ (X.node r (G.stepTo (G.left e) (number (e,true))))) = _
  rw [stepTo_num,dst_left];rfl

theorem signal_iff : M.signal X r e = M.signal Y r f ↔ M.shade X e = M.shade Y f ∧
    (X.node r (G.left e) = Y.node r (G.left f) ∧ X.node r (G.right e) = Y.node r (G.right f) ∨
     X.node r (G.left e) = Y.node r (G.right f) ∧ X.node r (G.right e) = Y.node r (G.left f)) := by
  simp only [signal_def,number_inj.eq_iff,Prod.mk.injEq]
  exact and_congr_right (fun _ => by omega)

theorem shade_dart (X : M.unroll.Ink) (a : G.Dart) :
    X.edge (G.src a) (number a) = M.shade X a.1 := by
  obtain ⟨e,_|_⟩ := a
  · have h := X.reverse (G.left e) _ ((G.num_port _ (e,true)).mpr rfl)
    change X.edge (G.stepTo (G.left e) (number (e,true)))
      (G.stepBack (G.left e) (number (e,true))) = _ at h
    rw [stepTo_num,stepBack_num] at h;exact h
  rfl

theorem signal_dart (X : M.unroll.Ink) (r : ℕ) (a : G.Dart) :
    X.face r (G.src a) (number a) = M.signal X r a.1 := by
  obtain ⟨e,_|_⟩ := a
  · have h := X.face_rev r (v:=G.left e) ((G.num_port _ (e,true)).mpr rfl)
    change X.face r (G.stepTo (G.left e) (number (e,true)))
      (G.stepBack (G.left e) (number (e,true))) = _ at h
    rw [stepTo_num,stepBack_num] at h;exact h
  rfl

theorem node_step (h : X.node (s+1) v = Y.node (s+1) u) (ht : G.touch e v) :
    ∃ f, M.signal X s e = M.signal Y s f := by
  obtain ⟨a,rfl,rfl⟩ := touch_port ht
  obtain ⟨i,hi,he⟩ := face_step h ((G.num_port _ a).mpr rfl)
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hi
  rw [← mem_ports.mp hb] at he
  exact ⟨b.1,(M.signal_dart _ _ a).symm.trans (he.trans (M.signal_dart _ _ b))⟩

theorem signal_step (h : M.signal X (s+1) e = M.signal Y (s+1) f)
    (ht : together e j) : ∃ k, together f k ∧ M.signal X s j = M.signal Y s k := by
  obtain ⟨v,hv,hj⟩ := ht
  obtain ⟨u,hu,he⟩ : ∃ u, G.touch f u ∧ X.node (s+1) v = Y.node (s+1) u := by
    rcases (M.signal_iff.mp h).2 with ⟨hl,hr⟩|⟨hl,hr⟩ <;> rcases hv with rfl|rfl
    · exact ⟨_,Or.inl rfl,hl⟩
    · exact ⟨_,Or.inr rfl,hr⟩
    · exact ⟨_,Or.inr rfl,hl⟩
    exact ⟨_,Or.inl rfl,hr⟩
  obtain ⟨a,rfl,rfl⟩ := touch_port hj
  obtain ⟨i,hi,hi'⟩ := face_step he ((G.num_port _ a).mpr rfl)
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hi
  rw [← mem_ports.mp hb] at hi'
  exact ⟨b.1,⟨_,mem_ports.mp hb ▸ hu,(G.dart_link b).ends.1⟩,
    (M.signal_dart _ _ a).symm.trans (hi'.trans (M.signal_dart _ _ b))⟩

theorem signal_near (h : M.signal X s e = M.signal Y s f)
    (hr : l+r ≤ s) (hj : j ∈ around e l) :
    ∃ k ∈ around f l, M.signal X r j = M.signal Y r k := by
  have ha := around_iff.mp hj
  clear hj
  induction ha generalizing r with
  | self => exact ⟨_,around_refl _ _,face_smaller h (by omega)⟩
  | hop _ ht ih =>
    obtain ⟨a,ha,he⟩ := ih (r:=r+1) (by omega)
    obtain ⟨b,hb,hb'⟩ := M.signal_step he ht
    exact ⟨b,around_iff.mpr ((around_iff.mp ha).hop hb),hb'⟩
theorem node_map (h : X.node r v = Y.node r u)
    (hv : ∀ a b, X.vertex a = Y.vertex b → X'.vertex a = Y'.vertex b)
    (he : ∀ a b, (∃ i, G.touch a i ∧ G.close v (r-1) i) → r ≠ 0 →
      M.shade X a = M.shade Y b → M.shade X' a = M.shade Y' b) :
    X'.node r v = Y'.node r u := by
  induction r generalizing v u with
  | zero => exact congrArg number (Prod.ext (hv _ _ (base h).1) (base h).2)
  | succ r ih =>
    obtain ⟨h₀,p,hp⟩ := step.mp h
    refine step.mpr ⟨ih h₀ (fun a b ha _ => ?_),p,?_⟩
    · obtain ⟨i,hi,hh⟩ := ha
      exact he _ _ ⟨i,hi,hh.mono (by omega)⟩ (by omega)
    intro i
    obtain ⟨he₀,hc⟩ := hp i
    generalize p i = j at he₀ hc ⊢
    obtain ⟨j,hj⟩ := j
    obtain ⟨i,hi⟩ := i
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    have hs := mem_ports.mp ha
    have hu := mem_ports.mp hb
    subst v u
    constructor
    · exact (M.shade_dart X' a).trans ((he _ _ ⟨_,(G.dart_link a).ends.1,.self _⟩
        (by omega) ((M.shade_dart X a).symm.trans (he₀.trans (M.shade_dart Y b)))).trans
        (M.shade_dart Y' b).symm)
    change X.node r (G.stepTo (G.src a) (number a)) = Y.node r (G.stepTo (G.src b) (number b)) at hc
    change X'.node r (G.stepTo (G.src a) (number a)) = Y'.node r (G.stepTo (G.src b) (number b))
    rw [stepTo_num,stepTo_num] at hc ⊢
    refine ih hc ?_
    rintro e f ⟨i,hi,hh⟩ hr
    have hn : G.close (G.src a) 1 (G.dst a) := Near.one ⟨_,G.dart_link a⟩
    exact he _ _ ⟨_,hi,(hn.trans hh).mono (by omega)⟩ (by omega)

theorem around_vertex (h : G.touch e v) (hn : G.close v r u) (ht : G.touch f u) :
    f ∈ around e (r+1) := by
  induction hn generalizing f with
  | self n => exact around_step (around_refl e n) h ht
  | hop _ hh ih =>
    obtain ⟨g,hg⟩ := hh
    exact around_step (ih hg.ends.1) hg.ends.2 ht

theorem signal_map (h : M.signal X r e = M.signal Y r f)
    (hv : ∀ a b, X.vertex a = Y.vertex b → X'.vertex a = Y'.vertex b)
    (he : ∀ a ∈ around e r, ∀ b,
      M.shade X a = M.shade Y b → M.shade X' a = M.shade Y' b) :
    M.signal X' r e = M.signal Y' r f := by
  have hh {v u : G.V} (ht : G.touch e v) (hx : X.node r v = Y.node r u) :
      X'.node r v = Y'.node r u := by
    refine M.node_map hx hv ?_
    rintro a b ⟨i,hi,hn⟩ hr
    exact he _ (around_iff.mpr ((around_iff.mp
      (around_vertex ht hn hi)).mono (by omega))) b
  obtain ⟨h₀,h₁⟩ := M.signal_iff.mp h
  exact M.signal_iff.mpr ⟨he _ (around_refl e r) _ h₀,h₁.imp
    (fun p => ⟨hh (Or.inl rfl) p.1,hh (Or.inr rfl) p.2⟩)
    (fun p => ⟨hh (Or.inl rfl) p.1,hh (Or.inr rfl) p.2⟩)⟩

end Model
end
end Bethe
