module
public import Cycles.Matching

@[expose] public section
namespace Cycles
noncomputable section
open Finset
open scoped Classical

/-- Reachability in at most the given number of steps. -/
inductive Near {I : Type} (A : I → I → Prop) (x : I) : ℕ → I → Prop
  | self (n : ℕ) : Near A x n x
  | hop {n : ℕ} {y z : I} (h : Near A x n y) (e : A y z) : Near A x (n+1) z

variable {I J : Type} {A : I → I → Prop} {B : J → J → Prop}
  {x y z : I} {u v : J} {k l m n : ℕ}

theorem Near.one (h : A x y) : Near A x 1 y := .hop (.self 0) h

theorem Near.zero (h : Near A x 0 y) : x = y := by cases h; rfl

theorem Near.mono (h : Near A x k y) (e : k ≤ l) : Near A x l y := by
  induction h generalizing l with
  | self => exact .self _
  | hop _ h ih =>
    cases l with
    | zero => omega
    | succ l => exact (ih (Nat.le_of_succ_le_succ e)).hop h

theorem Near.trans (h : Near A x k y) (h' : Near A y l z) : Near A x (k+l) z := by
  induction h' with
  | self => exact h.mono (Nat.le_add_right ..)
  | hop _ e ih => exact ih.hop e

theorem Near.symm (h : Near A x k y) (hs : ∀ a b, A a b → A b a) : Near A y k x := by
  induction h with
  | self => exact .self _
  | hop _ e ih =>
    exact ((Near.one (hs _ _ e)).trans ih).mono (Nat.add_comm ..).le

theorem Near.map (h : Near A x k y) {f : I → J}
    (he : ∀ i j, A i j → B (f i) (f j)) : Near B (f x) k (f y) := by
  induction h with
  | self => exact .self _
  | hop _ e ih => exact ih.hop (he _ _ e)

variable [Fintype I] [Fintype J]

def region (A : I → I → Prop) (x : I) (n : ℕ) := univ.filter (Near A x n)

@[simp] theorem mem_region : y ∈ region A x n ↔ Near A x n y := by simp [region]

structure Isometry (A : I → I → Prop) (B : J → J → Prop)
    (x : I) (u : J) (k : ℕ) (R : I → J → Prop) : Prop where
  matched : Match (region A x k) (region B u k) R
  root : R x u
  moves : ∀ {i i' j j'}, R i j → R i' j' → (A i i' ↔ B j j')

namespace Isometry
variable {R : I → J → Prop}

theorem refl (A : I → I → Prop) (x : I) (k : ℕ) :
    Isometry A A x x k (Match.diag (region A x k)) where
  matched := Match.refl _
  root := ⟨mem_region.mpr (.self _),rfl⟩
  moves h h' := by rw [h.2,h'.2]

theorem symm (h : Isometry A B x u k R) : Isometry B A u x k (flip R) where
  matched := h.matched.symm
  root := h.root
  moves e e' := (h.moves e e').symm

theorem trans {K : Type} [Fintype K] {C : K → K → Prop} {w : K} {Q : J → K → Prop}
    (h : Isometry A B x u k R) (t : Isometry B C u w k Q) :
    Isometry A C x w k (Match.thenR R Q) where
  matched := h.matched.trans t.matched
  root := ⟨u,h.root,t.root⟩
  moves a b := by
    obtain ⟨_,a,a'⟩ := a
    obtain ⟨_,b,b'⟩ := b
    exact (h.moves a b).trans (t.moves a' b')

theorem forward (h : Isometry A B x u n R) (hy : R y v)
    (hxy : Near A x l y) (hlen : l+k ≤ n) (hz : Near A y k z) :
    ∃ w, R z w ∧ Near B v k w := by
  induction hz with
  | self => exact ⟨_,hy,.self _⟩
  | hop ha e ih =>
    obtain ⟨w,hw,hw'⟩ := ih (by omega)
    obtain ⟨w',hw''⟩ := h.matched.fwd _ (mem_region.mpr ((hxy.trans (ha.hop e)).mono hlen))
    exact ⟨w', hw'',hw'.hop ((h.moves hw hw'').mp e)⟩

theorem near (h : Isometry A B x u n R) (hlen : k ≤ n) (hy : R y v) :
    Near A x k y ↔ Near B u k v := by
  constructor
  · intro he
    obtain ⟨w,hw,hw'⟩ := h.forward h.root (.self 0) (by omega : 0+k ≤ n) he
    rwa [h.matched.uniq hw hy] at hw'
  · intro he
    obtain ⟨w,hw,hw'⟩ := h.symm.forward h.root (.self 0) (by omega : 0+k ≤ n) he
    rwa [h.matched.inj hw hy] at hw'

theorem sub (h : Isometry A B x u n R) (hy : R y v)
    (hxy : Near A x l y) (hlen : l+k ≤ n) :
    Isometry A B y v k (fun i j => R i j ∧ Near A y k i) := by
  have huv := (h.near (show l ≤ n by omega) hy).mp hxy
  have he {z : I} {w : J} (e : R z w) : Near A y k z ↔ Near B v k w := by
    constructor
    · intro hz
      obtain ⟨_,ha,hb⟩ := h.forward hy hxy hlen hz
      rwa [h.matched.uniq ha e] at hb
    · intro hw
      obtain ⟨_,ha,hb⟩ := h.symm.forward hy huv hlen hw
      rwa [h.matched.inj ha e] at hb
  refine ⟨?_,⟨hy,.self _⟩, fun a b => h.moves a.1 b.1⟩
  have h' := h.matched.restrict (S' := region A y k) (T' := region B v k)
    (fun _ e => mem_region.mpr ((hxy.trans (mem_region.mp e)).mono hlen))
    (fun _ e => mem_region.mpr ((huv.trans (mem_region.mp e)).mono hlen))
    (fun e => by simp only [mem_region,he e])
  simpa only [mem_region] using h'

end Isometry
end
end Cycles
