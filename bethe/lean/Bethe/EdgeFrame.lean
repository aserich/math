module
public import Bethe.Signal

@[expose] public section
namespace Bethe.Model
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Graph Tree.Ink
variable {G : Graph} (M : Model G) {v u : G.V} {e f j : G.E} {a b : G.Dart}
    {r k l s : ℕ} {X Y X' Y' : M.unroll.Ink} {Q : Palette}

variable {P : Paint} {σ τ : Equiv.Perm G.E}

def portShade (g : G.E → ℕ) := Function.extend (number (A:=G.Dart))
  (fun a => g a.1) (fun _ => 0)

@[simp] theorem portShade_num (g : G.E → ℕ) (a : G.Dart) :
    portShade g (number a) = g a.1 := number_inj.extend_apply _ _ _

def tint (P : Paint) (g : G.E → ℕ) : M.unroll.Ink where
  vertex v := P.mark (M.b v)
  edge _ := portShade g
  reverse v i hi := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    change portShade g (G.stepBack v (number a)) = portShade g (number a)
    rw [G.stepBack_num v a,portShade_num,portShade_num];rfl

theorem shade_tint (P : Paint) (g : G.E → ℕ) (e : G.E) :
    M.shade (M.tint P g) e = g e := portShade_num _ (e,true)

def indexed (P : Paint) (σ : Equiv.Perm G.E) :=
  M.tint P (fun e => number (P.mark (M.w e),σ e))

def aligns (P : Paint) (r : ℕ) (e f : G.E) (σ : Equiv.Perm G.E) :=
  M.signal (M.indexed P σ) r e = M.signal (M.indexed P (Equiv.refl _)) r f

theorem shade_index :
    M.shade (M.indexed P σ) e = M.shade (M.indexed P τ) f ↔
      P.mark (M.w e) = P.mark (M.w f) ∧ σ e = τ f := by
  rw [indexed,indexed,shade_tint,shade_tint,number_inj.eq_iff,Prod.mk.injEq]

variable {M}

theorem aligns.main (h : M.aligns P r e f σ) :
    P.mark (M.w e) = P.mark (M.w f) ∧ σ e = f :=
  (M.shade_index.mp (M.signal_iff.mp h).1)

theorem aligns.map (h : M.aligns P r e f σ)
    (hv : ∀ a b, P.mark (M.b a) = P.mark (M.b b) → X.vertex a = Y.vertex b)
    (he : ∀ a ∈ around e r,
      P.mark (M.w a) = P.mark (M.w (σ a)) → M.shade X a = M.shade Y (σ a)) :
    M.signal X r e = M.signal Y r f := by
  refine M.signal_map h hv ?_
  intro a ha b hb
  obtain ⟨h₁,h₂⟩ := M.shade_index.mp hb
  change σ a = b at h₂
  subst b
  exact he a ha h₁

theorem aligns.inv (h : M.aligns P r e f σ) : M.aligns P r f e σ.symm :=
  Eq.symm (h.map (X:=M.indexed P (Equiv.refl _)) (Y:=M.indexed P σ.symm)
    (fun _ _ hv => hv) (fun _ _ h => M.shade_index.mpr ⟨h,(σ.symm_apply_apply _).symm⟩))

theorem aligns.comp (h : M.aligns P r e f σ) (k : M.aligns P r f j τ) :
    M.aligns P r e j (σ.trans τ) :=
  (h.map (X:=M.indexed P (σ.trans τ)) (Y:=M.indexed P τ)
    (fun _ _ hv => hv) (fun _ _ h => M.shade_index.mpr ⟨h,rfl⟩)).trans k

theorem aligns.part (h : M.aligns P s e f σ)
    (hl : l+r ≤ s) (hj : j ∈ around e l) :
    σ j ∈ around f l ∧ M.aligns P r j (σ j) σ := by
  obtain ⟨i,hi,he⟩ := M.signal_near h hl hj
  have hh : M.aligns P r j i σ := he
  rw [hh.main.2]
  exact ⟨hi,hh⟩

theorem aligns.ball (h : M.aligns P s e f σ) (j : G.E) : σ j ∈ around f s ↔ j ∈ around e s := by
  have ht : s+0 ≤ s := le_rfl
  exact ⟨fun hj => by simpa only [σ.symm_apply_apply] using (h.inv.part ht hj).1,
    fun hj => (h.part ht hj).1⟩

def frame (M : Model G) (P : Paint) : Frame G.E where
  B s e := around e s
  Iso := M.aligns P
  center _ _ := around_refl _ _
  grow h h' := around_grow h h'
  refl _ _ := rfl
  inv := aligns.inv
  comp := aligns.comp
  root h := h.main.2
  ball := aligns.ball
  sub h hr hk := (h.part hr hk).2

end
end Bethe.Model
