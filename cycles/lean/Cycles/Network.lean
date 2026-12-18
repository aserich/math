module
public import Cycles.Near

@[expose] public section
namespace Cycles
noncomputable section
open Finset
open scoped Classical

/-- Finite marked incidences. A port is a factor slot. For the edge
representation of a simple graph every incidence carries port zero. -/
structure Network (C : Type) where
  V : Type
  A : Type
  [fv : Fintype V]
  [fa : Fintype A]
  mark : A → C
  atPort : A → ℕ → V → Prop

attribute [instance] Network.fv Network.fa

namespace Network
variable {C : Type} (G : Network C)

abbrev Node := G.V ⊕ G.A
def var (i : G.V) : G.Node := Sum.inl i
def fac (a : G.A) : G.Node := Sum.inr a

def color : G.Node → Option C := Sum.elim (fun _ => none) (fun a => some (G.mark a))
def arc : G.Node → ℕ → G.Node → Prop
  | .inl i, p, .inr a => G.atPort a p i
  | _, _, _ => False

def adj (x y : G.Node) := ∃ p, G.arc x p y ∨ G.arc y p x

def ball (r : ℕ) (z : G.Node) := univ.filter (fun i => Near G.adj z r (G.var i))
def factors (r : ℕ) (z : G.Node) := univ.filter (fun a => Near G.adj z r (G.fac a))
def scope (a : G.A) := univ.filter (fun i => ∃ p, G.atPort a p i)
def incident (i : G.V) := univ.filter (fun a => ∃ p, G.atPort a p i)

variable {G} {H J : Network C} {r n l : ℕ} {x : G.Node} {y : H.Node}
  {i : G.V} {a : G.A} {p : ℕ}

@[simp] theorem mem_ball : i ∈ G.ball r x ↔ Near G.adj x r (G.var i) := by simp [ball]
@[simp] theorem mem_factors : a ∈ G.factors r x ↔ Near G.adj x r (G.fac a) := by simp [factors]
@[simp] theorem mem_scope : i ∈ G.scope a ↔ ∃ p, G.atPort a p i := by simp [scope]
@[simp] theorem mem_incident : a ∈ G.incident i ↔ ∃ p, G.atPort a p i := by simp [incident]

theorem adj_symm (G : Network C) (x y : G.Node) (h : G.adj x y) : G.adj y x :=
  h.imp (fun _ e => e.symm)

@[simp] theorem adj_iff : G.adj (G.var i) (G.fac a) ↔ i ∈ G.scope a := by
  simp [adj,var,fac,arc]

theorem reach (h : G.atPort a p i) : Near G.adj (G.var i) 1 (G.fac a) :=
  Near.one (adj_iff.mpr (mem_scope.mpr ⟨_,h⟩))

theorem backwards (h : G.atPort a p i) : Near G.adj (G.fac a) 1 (G.var i) :=
  (reach h).symm G.adj_symm

/-- Rooted isomorphism of induced marked incidence balls. -/
structure Iso (G H : Network C) (r : ℕ) (x : G.Node) (y : H.Node)
    (R : G.Node → H.Node → Prop) : Prop where
  base : Isometry G.adj H.adj x y r R
  kind : ∀ {u v}, R u v → G.color u = H.color v
  ports : ∀ {u v u' v'}, R u u' → R v v' → ∀ p, G.arc u p v ↔ H.arc u' p v'

def Related (G H : Network C) (r : ℕ) (x : G.Node) (y : H.Node) :=
  ∃ R, G.Iso H r x y R

namespace Iso
variable {R : G.Node → H.Node → Prop}
theorem refl (G : Network C) (r : ℕ) (x : G.Node) :
    G.Iso G r x x (Match.diag (region G.adj x r)) where
  base := Isometry.refl .. 
  kind h := congrArg _ h.2
  ports h k p := by rw [h.2,k.2]

theorem symm (h : G.Iso H r x y R) : H.Iso G r y x (flip R) where
  base := h.base.symm
  kind e := (h.kind e).symm
  ports e f p := (h.ports e f p).symm

theorem trans {z : J.Node} {Q : H.Node → J.Node → Prop}
    (h : G.Iso H r x y R) (t : H.Iso J r y z Q) : G.Iso J r x z (Match.thenR R Q) where
  base := h.base.trans t.base
  kind e := by obtain ⟨_,a,b⟩ := e; exact (h.kind a).trans (t.kind b)
  ports e f p := by
    obtain ⟨_,a,b⟩ := e
    obtain ⟨_,a',b'⟩ := f
    exact (h.ports a a' p).trans (t.ports b b' p)

theorem sub {u : G.Node} {v : H.Node} (h : G.Iso H n x y R) (he : R u v)
    (hx : Near G.adj x l u) (hl : l+r ≤ n) :
    G.Iso H r u v (fun i j => R i j ∧ Near G.adj u r i) where
  base := h.base.sub he hx hl
  kind e := h.kind e.1
  ports e f p := h.ports e.1 f.1 p

theorem v_fwd (h : G.Iso H r x y R) {i : G.V} (hi : i ∈ G.ball r x) :
    ∃ j, R (G.var i) (H.var j) := by
  obtain ⟨j,hj⟩ := h.base.matched.fwd _ (mem_region.mpr (mem_ball.mp hi))
  cases j with
  | inl j => exact ⟨j,hj⟩
  | inr b => have e := h.kind hj; simp [color,var] at e

theorem a_fwd (h : G.Iso H r x y R) {a : G.A} (ha : a ∈ G.factors r x) :
    ∃ b, R (G.fac a) (H.fac b) := by
  obtain ⟨b,hb⟩ := h.base.matched.fwd _ (mem_region.mpr (mem_factors.mp ha))
  cases b with
  | inl i => have e := h.kind hb; simp [color,fac] at e
  | inr b => exact ⟨b,hb⟩

theorem vars (h : G.Iso H r x y R) :
    Match (G.ball r x) (H.ball r y) (fun i j => R (G.var i) (H.var j)) where
  src e := mem_ball.mpr (mem_region.mp (h.base.matched.src e))
  tgt e := mem_ball.mpr (mem_region.mp (h.base.matched.tgt e))
  fwd _ hi := h.v_fwd hi
  rev _ hi := h.symm.v_fwd hi
  inj e f := Sum.inl.inj (h.base.matched.inj e f)
  uniq e f := Sum.inl.inj (h.base.matched.uniq e f)

theorem facts (h : G.Iso H r x y R) :
    Match (G.factors r x) (H.factors r y) (fun i j => R (G.fac i) (H.fac j)) where
  src e := mem_factors.mpr (mem_region.mp (h.base.matched.src e))
  tgt e := mem_factors.mpr (mem_region.mp (h.base.matched.tgt e))
  fwd _ hi := h.a_fwd hi
  rev _ hi := h.symm.a_fwd hi
  inj e f := Sum.inr.inj (h.base.matched.inj e f)
  uniq e f := Sum.inr.inj (h.base.matched.uniq e f)

theorem marks (h : G.Iso H r x y R) {a b} (e : R (G.fac a) (H.fac b)) :
    G.mark a = H.mark b := Option.some.inj (h.kind e)

theorem at_iff (h : G.Iso H r x y R) {i j a b} (hi : R (G.var i) (H.var j))
    (ha : R (G.fac a) (H.fac b)) (p : ℕ) : G.atPort a p i ↔ H.atPort b p j :=
  h.ports hi ha p

theorem incidences (h : G.Iso H r x y R) {i j a b} (hi : R (G.var i) (H.var j))
    (ha : R (G.fac a) (H.fac b)) : i ∈ G.scope a ↔ j ∈ H.scope b := by
  rw [mem_scope,mem_scope]
  exact exists_congr (h.at_iff hi ha)

end Iso
def Acts (G : Network C) (s : ℕ) (i j : G.V) (e : Equiv.Perm G.V) :=
  ∃ R, G.Iso G s (G.var i) (G.var j) R ∧
    ∀ ⦃k l⦄, R (G.var k) (G.var l) → e k = l

theorem acts_root {i j e} (h : G.Acts n i j e) : e i = j := by
  obtain ⟨_,hr,he⟩ := h
  exact he hr.base.root

theorem acts_inv {i j e} (h : G.Acts n i j e) : G.Acts n j i e.symm := by
  obtain ⟨_,hr,he⟩ := h
  exact ⟨_,hr.symm,fun _ _ h => e.symm_apply_eq.mpr (he h).symm⟩

theorem acts_comp {i j k e f} (h : G.Acts n i j e) (g : G.Acts n j k f) :
    G.Acts n i k (e.trans f) := by
  obtain ⟨_,hr,he⟩ := h
  obtain ⟨_,hs,hf⟩ := g
  refine ⟨_,hr.trans hs,?_⟩
  rintro u v ⟨w,hw,hw'⟩
  cases w with
  | inr a => have hc := hr.kind hw; simp [var,color] at hc
  | inl a => exact (congrArg f (he hw)).trans (hf hw')

theorem acts_ball {i j e} (h : G.Acts n i j e) (u : G.V) :
    e u ∈ G.ball n (G.var j) ↔ u ∈ G.ball n (G.var i) := by
  obtain ⟨_,hr,he⟩ := h
  exact hr.vars.mem_iff he u

theorem acts_sub {i j e k} (h : G.Acts n i j e) (hl : l+r ≤ n)
    (hk : k ∈ G.ball l (G.var i)) : G.Acts r k (e k) e := by
  obtain ⟨_,hr,he⟩ := h
  obtain ⟨b,hb⟩ := hr.v_fwd (mem_ball.mpr ((mem_ball.mp hk).mono (by omega)))
  rw [he hb]
  exact ⟨_,hr.sub hb (mem_ball.mp hk) hl,fun _ _ h => he h.1⟩

def frame (G : Network C) : Frame G.V where
  B n i := G.ball n (G.var i)
  Iso := G.Acts
  center _ _ := mem_ball.mpr (.self _)
  grow h h' _ h'' := mem_ball.mpr (((mem_ball.mp h').trans (mem_ball.mp h'')).mono h)
  refl l i := ⟨_,Iso.refl G l (G.var i),fun _ _ h => Sum.inl.inj h.2⟩
  inv h := acts_inv h
  comp h g := acts_comp h g
  root h := acts_root h
  ball h := acts_ball h
  sub h := acts_sub h

theorem acts_of_iso {s i j R} (h : G.Iso G s (G.var i) (G.var j) R) :
    ∃ e, G.frame.Iso s i j e ∧ ∀ ⦃k l⦄, R (G.var k) (G.var l) → e k = l := by
  obtain ⟨e,he⟩ := h.vars.extend
  exact ⟨e,⟨_,h,he⟩,he⟩

end Network
end
end Cycles
