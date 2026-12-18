module
public import Cycles.Gibbs
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Card

@[expose] public section
namespace Cycles
noncomputable section
open Finset Real
open scoped Classical

/-- A finite simple graph. The ordering of the two endpoints is immaterial. -/
structure Graph where
  V : Type
  E : Type
  [fv : Fintype V]
  [fe : Fintype E]
  [nv : Nonempty V]
  left : E → V
  right : E → V
  loopless : ∀ e, left e ≠ right e
  simple : ∀ e f, (left e = left f ∧ right e = right f) ∨
    (left e = right f ∧ right e = left f) → e = f

attribute [instance] Graph.fv Graph.fe Graph.nv

namespace Graph
variable (G : Graph)

abbrev n : ℝ := Fintype.card G.V
abbrev m : ℝ := Fintype.card G.E

theorem n_pos : 0 < G.n := by
  exact_mod_cast (Fintype.card_pos (α := G.V))

def hasEnd (e : G.E) (v : G.V) := G.left e = v ∨ G.right e = v
def star (v : G.V) : Finset G.E := univ.filter (G.hasEnd · v)
def bounded (d : ℕ) : Prop := ∀ v, (G.star v).card ≤ d

theorem handshake (f : G.E → ℝ) :
    (∑ v, ∑ e ∈ G.star v, f e) = 2 * ∑ e, f e := by
  simp only [star, sum_filter]
  rw [sum_comm, Finset.mul_sum]
  apply sum_congr rfl
  intro e _
  calc
    _ = ∑ v : G.V, ((if G.left e = v then f e else 0) +
           (if G.right e = v then f e else 0)) := by
      apply sum_congr rfl
      intro v _
      by_cases h : G.left e = v
      · have h' : G.right e ≠ v := fun a => G.loopless e (h.trans a.symm)
        simp [hasEnd,h,h']
      · simp [hasEnd,h]
    _ = _ := by simp [sum_add_distrib, two_mul]

theorem edges_bound {d : ℕ} (h : G.bounded d) : 2 * G.m ≤ d * G.n := by
  have hh := G.handshake (fun _ => 1)
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at hh
  unfold m n
  rw [← hh, mul_comm (d : ℝ), ← nsmul_eq_mul, ← card_univ, ← sum_const]
  exact sum_le_sum fun v _ => Nat.cast_le.mpr (h v)

/-- Connected by a path of open edges, including the empty path. -/
def conn (A : Finset G.E) :=
  Relation.EqvGen (fun v u : G.V => ∃ e ∈ A, G.left e = v ∧ G.right e = u)

variable {G} {A B : Finset G.E} {v u z : G.V}

theorem conn.refl (v : G.V) : G.conn A v v := Relation.EqvGen.refl _
theorem conn.symm (h : G.conn A v u) : G.conn A u v := Relation.EqvGen.symm _ _ h
theorem conn.trans (h : G.conn A v u) (k : G.conn A u z) : G.conn A v z :=
  Relation.EqvGen.trans _ _ _ h k
theorem conn.edge {e : G.E} (h : e ∈ A) : G.conn A (G.left e) (G.right e) :=
  .rel _ _ ⟨e,h,rfl,rfl⟩
theorem conn.mono (h : G.conn A v u) (k : A ⊆ B) : G.conn B v u :=
  Relation.EqvGen.mono (by
    intro i j hij
    obtain ⟨e,he,hi,hj⟩ := hij
    exact ⟨e,k he,hi,hj⟩) _ _ h

theorem conn.closed {S : G.V → Prop} (h : G.conn A v u)
    (k : ∀ e ∈ A, S (G.left e) ↔ S (G.right e)) : S v ↔ S u := by
  induction h with
  | rel v u h => obtain ⟨e,he,rfl,rfl⟩ := h; exact k e he
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ik => exact ih.trans ik

variable (G)
def comp (A : Finset G.E) (v : G.V) := univ.filter (G.conn A v)
def comps (A : Finset G.E) := univ.image (G.comp A)
def k (A : Finset G.E) := (G.comps A).card

variable {G}

@[simp] theorem mem_comp : u ∈ G.comp A v ↔ G.conn A v u := by simp [comp]

theorem comp_pos (A : Finset G.E) (v : G.V) : 0 < (G.comp A v).card :=
  card_pos.mpr ⟨v,mem_comp.mpr (conn.refl v)⟩

theorem conn.comp_eq (h : G.conn A v u) : G.comp A v = G.comp A u := by
  ext z
  simp only [mem_comp]
  exact ⟨h.symm.trans, h.trans⟩

theorem comp_eq_iff : G.comp A v = G.comp A u ↔ G.conn A v u := by
  refine ⟨fun h => ?_, conn.comp_eq⟩
  apply mem_comp.mp
  rw [h]
  exact mem_comp.mpr (conn.refl u)

theorem comp_mono (v : G.V) (h : A ⊆ B) : G.comp A v ⊆ G.comp B v :=
  fun _ h' => mem_comp.mpr ((mem_comp.mp h').mono h)

theorem fiber {S : Finset G.V} (h : S ∈ G.comps A) :
    univ.filter (fun v => G.comp A v = S) = S := by
  obtain ⟨v,_,rfl⟩ := mem_image.mp h
  ext u
  simp only [mem_filter, mem_univ, true_and, mem_comp, comp_eq_iff]
  exact ⟨conn.symm,conn.symm⟩

theorem sum_components (A : Finset G.E) (f : Finset G.V → ℝ) :
    ∑ S ∈ G.comps A, f S = ∑ v, f (G.comp A v) / (G.comp A v).card := by
  have h : ∀ v ∈ (univ : Finset G.V), G.comp A v ∈ G.comps A :=
    fun v hv => mem_image_of_mem _ hv
  rw [← sum_fiberwise_of_maps_to h (fun v => f (G.comp A v) / (G.comp A v).card)]
  apply sum_congr rfl
  intro S hS
  have pos : 0 < (S.card : ℝ) := by
    obtain ⟨v,_,rfl⟩ := mem_image.mp hS
    exact_mod_cast comp_pos A v
  symm
  calc
    _ = ∑ _ ∈ univ.filter (fun v => G.comp A v = S), f S / S.card := by
      apply sum_congr rfl
      intro v hv
      rw [(mem_filter.mp hv).2]
    _ = f S := by rw [fiber hS, sum_const, nsmul_eq_mul, mul_div_cancel₀ _ pos.ne']

theorem k_root (A : Finset G.E) :
    (G.k A : ℝ) = ∑ v, (1 : ℝ) / (G.comp A v).card := by
  simpa [k] using (sum_components A (fun _ => 1))

theorem k_empty : G.k ∅ = Fintype.card G.V := by
  have hi : Function.Injective (G.comp ∅) := by
    intro x y h
    have p := comp_eq_iff.mp h
    exact (p.closed (S := fun z => x = z) (by simp)).mp rfl
  rw [k, comps, card_image_of_injective _ hi, card_univ]

variable (G)
def Z (q w : ℝ) := ∑ A : Finset G.E, q ^ G.k A * w ^ A.card
def P (q w : ℝ) := log (G.Z q w) / G.n

theorem Z_zero (q : ℝ) : G.Z q 0 = q ^ Fintype.card G.V := by
  unfold Z
  rw [sum_eq_single ∅]
  · simp [k_empty]
  · intro A _ h
    rw [zero_pow (Finset.card_ne_zero.mpr (nonempty_iff_ne_empty.mpr h)), mul_zero]
  · simp

theorem P_zero (q : ℝ) : G.P q 0 = log q := by
  rw [P,Z_zero, log_pow, mul_div_cancel_left₀ _ G.n_pos.ne']

end Graph
end
end Cycles
