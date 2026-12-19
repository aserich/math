module
public import Occupy.Separate

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {I J C : Type} {T U : Finset (I × J)} {e : I ≃ J} {f : I → C} {g : J → C}

def assigned (T : Finset (I × J)) (e : I ≃ J) := ∀ p ∈ T, e p.1 = p.2
def agrees (T : Finset (I × J)) (f : I → C) (g : J → C) := ∀ p ∈ T, g p.2 = f p.1

structure Valid (T : Finset (I × J)) (f : I → C) (g : J → C) : Prop where
  left : Set.InjOn Prod.fst (T : Set (I × J))
  right : Set.InjOn Prod.snd (T : Set (I × J))
  colors : agrees T f g

theorem Valid.mono (h : Valid T f g) (hs : U ⊆ T) : Valid U f g :=
  ⟨h.left.mono hs,h.right.mono hs,fun p hp => h.colors p (hs hp)⟩

theorem Valid.empty (f : I → C) (g : J → C) : Valid ∅ f g := by
  constructor <;> simp [agrees]

theorem Valid.of_assigned (h : assigned T e) (hg : ∀ i, g (e i) = f i) :
    Valid T f g := by
  refine ⟨?_,?_,fun p hp => by rw [← h p hp,hg]⟩
  · intro p hp q hq he
    exact Prod.ext he (by rw [← h p hp,he,h q hq])
  · intro p hp q hq he
    exact Prod.ext (e.injective ((h p hp).trans (he.trans (h q hq).symm))) he

theorem Valid.left_inj (h : Valid T f g) :
    Function.Injective (fun i : ↥T => i.val.1) :=
  fun i j he => Subtype.ext (h.left i.property j.property he)

theorem Valid.right_inj (h : Valid T f g) :
    Function.Injective (fun i : ↥T => i.val.2) :=
  fun i j he => Subtype.ext (h.right i.property j.property he)

theorem sep_iff {B : Type} {x : B → I} {y : B → J} (hx : Function.Injective x)
    (hy : Function.Injective y) (hc : ∀ b, g (y b) = f (x b)) (e : I ≃ J) :
    (∀ i, separate y g (e i) = separate x f i) ↔
      (∀ i, g (e i) = f i) ∧ ∀ b, e (x b) = y b := by
  constructor
  · intro h
    have he (b) := ((sep_right hy g (e (x b)) b).mp ((h _).trans (sep_hit hx f b))).symm
    refine ⟨fun i => ?_,he⟩
    by_cases h0 : ∃ b, x b = i
    · obtain ⟨b,rfl⟩ := h0
      rw [he,hc]
    exact ((sep_left hy g _ _).mp ((h i).trans (sep_miss h0 f))).1
  · rintro ⟨h,hh⟩ i
    by_cases hi : ∃ j, x j = i
    · obtain ⟨b,rfl⟩ := hi
      rw [hh,sep_hit hx,sep_hit hy]
    have hj : ¬∃ j, y j = e i := by
      rintro ⟨j,hj⟩
      exact hi ⟨j,e.injective ((hh j).trans hj)⟩
    rw [sep_miss hi,sep_miss hj,h]

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [DecidableEq C]

def extW (f : I → C) (g : J → C) (T : Finset (I × J)) :=
  (box f g).filter (fun e => ∀ p ∈ T, e p.1 = p.2)
def useCount (T : Finset (I × J)) (f : I → C) (c : C) :=
  (T.filter fun p => f p.1 = c).card

@[simp] theorem in_extW : e ∈ extW f g T ↔ e ∈ box f g ∧ assigned T e := mem_filter

@[simp] theorem extW_empty (f : I → C) (g : J → C) : extW f g ∅ = box f g := by
  ext; simp [assigned]

theorem extW_valid (h : e ∈ extW f g T) : Valid T f g :=
  Valid.of_assigned (in_extW.mp h).2 (in_box.mp (in_extW.mp h).1)

theorem extW_sep (h : Valid T f g) :
    extW f g T = box (separate (fun p : ↥T => p.val.1) f)
      (separate (fun p : ↥T => p.val.2) g) := by
  ext e
  rw [in_extW,in_box,in_box,sep_iff h.left_inj h.right_inj (fun p => h.colors p.val p.property)]
  simp [assigned]
end
end Occupy
