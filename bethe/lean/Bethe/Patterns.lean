module
public import Bethe.Positions

@[expose] public section
namespace Bethe.CM
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.GW

def visited (a : Pos → Tag) : ℕ → Finset Pos
  | 0 => univ.image top
  | r+1 => univ.image top ∪ (visited a r).biUnion (fun u =>
      (range (arity u (a u))).image (nextPos u))

variable {r : ℕ} {a : Pos → Tag} {u : Pos} {j : ℕ}

theorem seen (a : Pos → Tag) (r : ℕ) (b : Bool) : top b ∈ visited a r := by
  cases r
  · exact mem_image.mpr ⟨b,mem_univ _,rfl⟩
  exact mem_union_left _ (mem_image.mpr ⟨b,mem_univ _,rfl⟩)

theorem visited_next : nextPos u j ∈ visited a (r+1) ↔
    u ∈ visited a r ∧ j < arity u (a u) := by
  rw [visited,mem_union,mem_biUnion]
  constructor
  · rintro (he|⟨v,hv,he⟩)
    · obtain ⟨b,_,h⟩ := mem_image.mp he
      exact False.elim ((nonstem u j) (h ▸ stem_top b))
    obtain ⟨k,hk,h⟩ := mem_image.mp he
    have hu : v = u := congrArg parent h
    have hj : k = j := congrArg ordinal h
    exact ⟨hu ▸ hv,hu ▸ hj ▸ mem_range.mp hk⟩
  rintro ⟨ha,hb⟩
  exact .inr ⟨u,ha,mem_image.mpr ⟨j,mem_range.mpr hb,rfl⟩⟩

theorem visited_zero : nextPos u j ∉ visited a 0 := by
  intro h
  obtain ⟨b,_,h⟩ := mem_image.mp h
  exact nonstem u j (h ▸ stem_top b)

theorem visited_down : u ∈ visited a r ↔ u ∈ visited a (r+1) ∧ depth u ≤ r := by
  induction r generalizing u with
  | zero =>
    induction u using pos_induction with
    | rootCase b => simp [seen]
    | stepCase v i ih => simp [visited_zero]
  | succ r ih =>
    induction u using pos_induction with
    | rootCase b => simp [seen]
    | stepCase v i _ =>
      rw [visited_next,visited_next,ih,depth_next,Nat.succ_le_succ_iff]
      tauto

theorem visited_step : nextPos u j ∈ visited a r ↔
    u ∈ visited a r ∧ depth u < r ∧ j < arity u (a u) := by
  cases r
  · simp [visited_zero]
  rw [visited_next,visited_down, Nat.lt_succ_iff,and_assoc]

structure Pattern (r : ℕ) where
  nodes : Finset Pos
  info : Pos → Tag
  first : ∀ b, top b ∈ nodes
  step : ∀ u j, nextPos u j ∈ nodes ↔
    u ∈ nodes ∧ depth u < r ∧ j < arity u (info u)
  legal : ∀ u ∈ nodes, ¬stem u → (info u).slot < (info u).deg
  init : ∀ b, (info (top b)).slot = 0 ∧ (info (top b)).bond = 0
  away : ∀ u ∉ nodes, info u = default

namespace Pattern

def grow (r : ℕ) (a : Pos → Tag) (ha : ∀ u, ¬stem u → (a u).slot < (a u).deg)
    (hi : ∀ b, (a (top b)).slot = 0 ∧ (a (top b)).bond = 0) : Pattern r where
  nodes := visited a r
  info u := if u ∈ visited a r then a u else default
  first := seen a r
  step u i := by
    rw [visited_step]
    by_cases h : u ∈ visited a r <;> simp [h]
  legal u h := by rw [ite_eq_left h]; exact ha u
  init b := by rw [ite_eq_left (seen a r b)];exact hi b
  away _ h := ite_eq_right h

variable (A : Pattern r)

abbrev Node := ↥A.nodes
abbrev Link := {u : A.Node // ¬stem u.val}
def base (b : Bool) : A.Node := ⟨top b,A.first b⟩

theorem eq {A B : Pattern r} (hn : A.nodes = B.nodes)
    (hi : ∀ u ∈ A.nodes, A.info u = B.info u) : A = B := by
  have he : A.info = B.info := funext fun u => by
    by_cases h : u ∈ A.nodes
    · exact hi u h
    rw [A.away u h,B.away u (hn ▸ h)]
  cases A;cases B;congr

instance : Countable (Pattern r) := by
  let f (B : Pattern r) : Finset (Pos × Tag) := B.nodes.image (fun z => (z,B.info z))
  have mem (B : Pattern r) (z : Pos) (b : Tag) : (z,b) ∈ f B ↔ z ∈ B.nodes ∧ B.info z = b :=
    by
      unfold f
      rw [mem_image]
      constructor
      · rintro ⟨y,hy,he⟩
        obtain ⟨rfl,hb⟩ := Prod.mk.inj he
        exact ⟨hy,hb⟩
      rintro ⟨hz,rfl⟩
      exact ⟨z,hz,rfl⟩
  refine Function.Injective.countable (f:=f) ?_
  intro B E h
  have hi (z b) := (mem B z b).symm.trans ((congrArg (fun s => (z,b) ∈ s) h).to_iff.trans
    (mem E z b))
  exact eq (by ext z;exact ⟨fun hz => ((hi z _).mp ⟨hz,rfl⟩).1,
    fun hz => ((hi z _).mpr ⟨hz,rfl⟩).1⟩) fun z hz => ((hi z _).mp ⟨hz,rfl⟩).2.symm

end Pattern
end
end Bethe.CM
