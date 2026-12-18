module
public import Bethe.Charts

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Labels
namespace Tree
variable (T : Tree)
structure Decor where
  tag : T.V → ℕ → Pair
  meas : ∀ i, Measurable fun v => tag v i
  symm : ∀ v, ∀ i ∈ T.ports v, T.flip tag v i = tag v i

def random : T.seeds.Decor := ⟨T.read,T.mread,fun x _ h => T.read_rev x h⟩

namespace Decor
variable {T} (Z : T.Decor) (P : Paint) (g : ℕ → Pair → ℕ)

def ink : T.Ink where
  vertex v := P.mark (T.b v)
  edge v i := g (P.mark (T.w v i)) (Z.tag v i)
  reverse v i hi := congrArg₂ g (congrArg P.mark (T.same _ _ hi)) (Z.symm v i hi)

theorem ink_meas (hg : Measurable (Function.uncurry g)) : (Z.ink P g).measurable :=
  ⟨P.meas.comp T.mb,fun i => hg.comp ((P.meas.comp (T.mw i)).prodMk (Z.meas i))⟩

theorem random_ink (T : Tree) : T.random.ink P g = Ink.sprinkle labelLaw g (Ink.plain T P) := rfl
end Decor
end Tree

namespace Model
open Graph
variable {G : Graph} (M : Model G) {F H A B D : Finset G.E} {e f : G.E} {i : G.V}

variable {v u : G.V} {r R l : ℕ} {η : ℝ}


def portTag (z : G.E → Pair) : ℕ → Pair :=
  Function.extend (number (A:=G.Dart)) (fun a => z a.1) (fun _ => 0)

@[simp] theorem portTag_num (z : G.E → Pair) (a : G.Dart) :
    portTag z (number a) = z a.1 := number_inj.extend_apply _ _ _

def tags (z : G.E → Pair) : M.unroll.Decor where
  tag _ := portTag z
  meas _ := measurable_const
  symm v i hi := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    change portTag z (G.stepBack v (number a)) = portTag z (number a)
    rw [G.stepBack_num v a,portTag_num,portTag_num];rfl

theorem tags_meas (v : G.V) (i : ℕ) : Measurable (fun z => (M.tags z).tag v i) := by
  by_cases hi : ∃ a : G.Dart, number a = i
  · obtain ⟨a,rfl⟩ := hi
    simp only [tags,portTag_num]
    exact measurable_pi_apply _
  simp only [tags,portTag,Function.extend_apply' _ _ _ hi]
  exact measurable_const

theorem tags_node (P : Paint) (g : ℕ → Pair → ℕ)
    (C : G.Chart (G.inner (G.ball v R)) v) (z : Ω) (hu : G.ball u r ⊆ G.ball v R) :
    ((M.tags (z ∘ C.address)).ink P g).node r u =
    (M.unroll.random.ink P g).node r (u,z ∘ C.route u) := by
  induction r generalizing u with
  | zero => rfl
  | succ r ih =>
    refine Tree.Ink.step.mpr ⟨ih (fun _ h => hu (mem_ball.mpr ((mem_ball.mp h).mono (Nat.le_succ _)))),
      Equiv.refl _,fun i => ?_⟩
    obtain ⟨i,hi⟩ := i
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    have hs := mem_ports.mp ha
    subst u
    have h1 : G.close (G.src a) 1 (G.dst a) := Near.one ⟨_,G.dart_link a⟩
    have h2 := Subset.trans (ball_sub h1 (show 1+r ≤ r+1 by omega)) hu
    have he := (G.dart_link a).inner (hu (in_ball _ _)) (h2 (in_ball _ _))
    constructor
    · change g (P.mark (M.portWeight (number a))) (portTag (z ∘ C.address) (number a)) =
        g (P.mark (M.portWeight (number a))) (z (C.route (G.src a)
          [(number a,G.stepBack (G.src a) (number a))]))
      rw [portTag_num,Function.comp_apply,stepBack_num,← C.address_dart a he]
      rfl
    change ((M.tags (z ∘ C.address)).ink P g).node r (G.stepTo (G.src a) (number a)) =
      (M.unroll.random.ink P g).node r (G.stepTo (G.src a) (number a),
       Address.shift (number a,G.stepBack (G.src a) (number a)) (z ∘ C.route (G.src a)))
    rw [stepTo_num,stepBack_num,ih h2,C.step a he]
    rfl

theorem tags_root (P : Paint) (g : ℕ → Pair → ℕ) (h : G.Forest (G.ball v r)) :
    ∃ a : G.E → Address, MeasurePreserving (fun z : Ω => z ∘ a) Labels.law (Measure.pi (fun _ => labelLaw)) ∧
      ∀ z, ((M.tags (z ∘ a)).ink P g).node r v = (M.unroll.random.ink P g).node r (v,z) := by
  obtain ⟨C⟩ := h.charts (Subset.refl _) v
  exact ⟨_,C.preserve labelLaw,fun z => by
    simpa only [C.root,Function.comp_id] using M.tags_node P g C z (Subset.refl _)⟩

end Model
end
end Bethe
