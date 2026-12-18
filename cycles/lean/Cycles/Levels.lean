module
public import Cycles.Greedy

@[expose] public section
namespace Cycles
noncomputable section
open Finset Real
open scoped Classical

/-- Increasing differences on a sublattice. -/
def AttractiveOn {T : Type} [Lattice T]
    (H : T → ℝ) (good : T → Prop) : Prop :=
  ∀ x y, good x → good y → H x + H y ≤ H (x ⊔ y) + H (x ⊓ y)

def Attractive {T : Type} [Lattice T]
    (H : T → ℝ) : Prop := ∀ x y, H x + H y ≤ H (x ⊔ y) + H (x ⊓ y)

namespace Levels
open Greedy

variable {I X J : Type} [Fintype I] [DecidableEq I] [Fintype X] [LinearOrder X]
  [OrderBot X] [LinearOrder J]
abbrev Col (I X : Type) := I × X

def row (y : I → X) : Finset (Col I X) := univ.filter (fun k => k.2 ≤ y k.1)

def state (s : Finset (Col I X)) (i : I) : X :=
  (univ.filter (fun a => (i,a) ∈ s)).sup id

def Down (s : Finset (Col I X)) : Prop := ∀ i a, (i,a) ∈ s → ∀ b, b < a → (i,b) ∈ s

omit [DecidableEq I] [OrderBot X] in
@[simp] theorem mem_row {y : I → X} {k : Col I X} : k ∈ row y ↔ k.2 ≤ y k.1 := by
  simp [row]

omit [DecidableEq I] [OrderBot X] in
theorem row_down (y : I → X) : Down (row y) :=
  fun _ _ h _ h' => mem_row.mpr (h'.le.trans (mem_row.mp h))

omit [Fintype I] in
theorem state_ge {s : Finset (Col I X)} (hs : Down s) (i : I) (a : X) :
    a ≤ state s i ↔ a = ⊥ ∨ (i,a) ∈ s := by
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ a) with ha|ha
  · simp [← ha]
  rw [state,Finset.le_sup_iff ha,or_iff_right ha.ne']
  constructor
  · rintro ⟨b,hb,hab⟩
    rcases eq_or_lt_of_le hab with e|h
    · rw [e]; exact (mem_filter.mp hb).2
    · exact hs i b (mem_filter.mp hb).2 a h
  exact fun h => ⟨a, mem_filter.mpr ⟨mem_univ _,h⟩,le_rfl⟩

@[simp] theorem state_row (y : I → X) : state (row y) = y := by
  funext i
  exact le_antisymm (by
    rcases (state_ge (row_down y) i (state (row y) i)).mp le_rfl with h|h
    · exact h.le.trans bot_le
    · exact mem_row.mp h)
    ((state_ge (row_down y) i (y i)).mpr (Or.inr ((mem_row (k := (i,y i))).mpr le_rfl)))

omit [Fintype I] [Fintype X] [OrderBot X] in
theorem Down.inter {s t : Finset (Col I X)} (hs : Down s) (ht : Down t) : Down (s ∩ t) :=
  fun i a h b h' => mem_inter.mpr
    ⟨hs i a (mem_inter.mp h).1 b h',ht i a (mem_inter.mp h).2 b h'⟩

omit [Fintype I] [Fintype X] [OrderBot X] in
theorem Down.union {s t : Finset (Col I X)} (hs : Down s) (ht : Down t) : Down (s ∪ t) :=
  fun i a h b h' => mem_union.mpr ((mem_union.mp h).imp (fun v => hs i a v b h')
    (fun v => ht i a v b h'))

omit [Fintype I] in
theorem state_inter {s t : Finset (Col I X)} (hs : Down s) (ht : Down t) :
    state (s ∩ t) = state s ⊓ state t := by
  funext i
  apply eq_of_forall_le_iff
  intro a
  simp only [Pi.inf_apply,le_inf_iff,state_ge hs,state_ge ht,state_ge (hs.inter ht),mem_inter,
    or_and_left]

omit [Fintype I] in
theorem state_union {s t : Finset (Col I X)} (hs : Down s) (ht : Down t) :
    state (s ∪ t) = state s ⊔ state t := by
  funext i
  apply eq_of_forall_le_iff
  intro a
  simp only [Pi.sup_apply,le_max_iff,state_ge hs,state_ge ht,state_ge (hs.union ht),mem_union]
  tauto

def Respects (p : Col I X → ℝ) (r : Col I X → J) : Prop :=
  ∀ i a b, b < a → key p r (i,b) < key p r (i,a)

omit [DecidableEq I] [OrderBot X] in
theorem prior_down {p : Col I X → ℝ} {r : Col I X → J} (h : Respects p r) (k : Col I X) :
    Down (prior p r k) := by
  intro i a ha b hb
  exact mem_before.mpr ⟨mem_univ _,(h i a b hb).trans (mem_before.mp ha).2⟩

omit [OrderBot X] in
theorem prefix_down {p : Col I X → ℝ} {r : Col I X → J} (h : Respects p r) (k : Col I X) :
    Down (insert k (prior p r k)) := by
  intro i a ha b hb
  apply mem_insert_of_mem
  rcases mem_insert.mp ha with rfl|ha
  · exact mem_before.mpr ⟨mem_univ _,h i a b hb⟩
  · exact prior_down h k i a ha b hb

/-- Converts supermodularity on spins into a bound for the increments of every
greedy prefix. Only states of the two prefixes need to be in the domain. -/
theorem increments (H : (I → X) → ℝ) (good : (I → X) → Prop) (hm : AttractiveOn H good)
    {p : Col I X → ℝ} {r : Col I X → J} (h : Respects p r)
    (y : I → X) (k : Col I X) (hk : k ∈ row y)
    (h1 : good (state (insert k (prior p r k) ∩ row y)))
    (h2 : good (state (prior p r k))) :
    H (state (insert k (prior p r k) ∩ row y)) + H (state (prior p r k)) ≤
    H (state (insert k (prior p r k))) + H (state (prior p r k ∩ row y)) := by
  have e := hm _ _ h1 h2
  have ht := (prefix_down h k).inter (row_down y)
  have ha : (insert k (prior p r k) ∩ row y) ∪ prior p r k = insert k (prior p r k) := by
    ext j
    by_cases hj : j = k <;> simp [hj,hk]
  have hb : (insert k (prior p r k) ∩ row y) ∩ prior p r k = prior p r k ∩ row y := by
    ext j
    simp only [mem_inter,mem_insert]
    tauto
  rwa [← state_union ht (prior_down h k),← state_inter ht (prior_down h k),ha,hb] at e
/-- The upper affine witness, at a prescribed order of the spin levels. -/
theorem linear (H : (I → X) → ℝ) (hm : Attractive H)
    {p : Col I X → ℝ} {r : Col I X → J} (hr : Function.Injective r) (h : Respects p r)
    (y : I → X) :
    H y ≤ H (state ∅) + ∑ k : Col I X,
      (if k.2 ≤ y k.1 then (1:ℝ) else 0) * delta (H ∘ state) p r k := by
  have hh : AttractiveOn H (fun _ => True) := fun x z _ _ => hm x z
  simpa only [Function.comp_apply,mem_row,state_row] using
    greedy_bound (H ∘ state) p r hr (row y) (fun k hk => increments H _ hh h y k hk trivial trivial)

variable (d : I → Dist X)
def marg (k : Col I X) := (d k.1).tail k.2

theorem common (z : ℝ) (hz : z ≤ 1) :
    state (cut (marg d) z) = fun i => (d i).draw z := by
  have h : cut (marg d) z = row (fun i => (d i).draw z) := by
    ext k
    simp only [mem_cut,mem_row,Dist.draw_ge _ z hz,marg]
  rw [h,state_row]

omit [Fintype I] [DecidableEq I] [OrderBot X] in
theorem respects {r : Col I X → J} (hr : ∀ i a b, b < a → r (i,b) < r (i,a)) :
    Respects (marg d) r := by
  intro i a b h
  apply key_lt.mpr
  exact ((d i).tail_anti h.le).lt_or_eq.imp id (fun e => ⟨e,hr _ _ _ h⟩)

end Levels

namespace Sorted
open Levels Greedy

variable {I X : Type} [Fintype I] [LinearOrder I] [Fintype X] [LinearOrder X] [OrderBot X]
  (d : I → Dist X)

def MonotoneTails : Prop := ∀ a b : I, a ≤ b → ∀ c : X, (d b).tail c ≤ (d a).tail c

omit [Fintype I] in
theorem anti_draw (h : MonotoneTails d) {z : ℝ} (hz : z ≤ 1) :
    Antitone (fun i => (d i).draw z) := by
  intro a b hab
  rw [Dist.draw_ge _ _ hz]
  exact le_trans (((d b).draw_ge z hz _).mp le_rfl) (h a b hab _)

omit [Fintype I] in
theorem anti_state {s : Finset (Col I X)} (hs : Down s)
    (h : ∀ a b : I, a < b → ∀ c : X, (b,c) ∈ s → (a,c) ∈ s) :
    Antitone (state s) := by
  intro a b hab
  rcases hab.eq_or_lt with e|he
  · rw [e]
  exact (state_ge hs a _).mpr (((state_ge hs b (state s b)).mp le_rfl).imp id (h a b he _))

theorem sorted_payoff {Y : Type} [Fintype Y] (law : Dist Y) (v : Y → I → X)
    (hv : ∀ y, Antitone (v y)) (hd : ∀ i, law.image (fun y => v y i) = d i)
    (hm : MonotoneTails d) (H : (I → X) → ℝ) (hs : AttractiveOn H Antitone)
    (g : Grid) (hg : ∀ i a, (d i).tail a ∈ g.pts) :
    law.E (fun y => H (v y)) ≤ g.law.E (fun z => H (fun i => (d i).draw z.val)) := by
  let r : Col I X → Lex (I × X) := toLex
  have hr : Function.Injective r := toLex.injective
  have ht : Respects (marg d) r :=
    respects d fun _ _ _ h => Prod.Lex.right _ h
  have hk (a b : I) (hab : a < b) (c : X) :
      key (marg d) r (a,c) < key (marg d) r (b,c) :=
    key_lt.mpr ((hm _ _ hab.le c).lt_or_eq.imp id (fun e => ⟨e,Prod.Lex.left _ _ hab⟩))
  have hp (k : Col I X) : law.E (fun y => if k ∈ row (v y) then 1 else 0) = marg d k := by
    simp only [mem_row,marg,← hd,Dist.tail,Dist.image_E]
  have he := rearrange law g (fun y => row (v y)) (H ∘ state) (marg d) r hr hp
    (fun k => hg k.1 k.2) (by
      intro y k hy
      apply increments H Antitone hs ht (v y) k hy
      · rw [state_inter (prefix_down ht k) (row_down _),state_row]
        refine Antitone.inf (anti_state (prefix_down ht k) ?_) (hv y)
        intro a b hab c hc
        apply mem_insert_of_mem
        rcases mem_insert.mp hc with e|e
        · rw [← e]
          exact mem_before.mpr ⟨mem_univ _,hk a b hab c⟩
        · exact mem_before.mpr ⟨mem_univ _,(hk a b hab c).trans (mem_before.mp e).2⟩
      · exact anti_state (prior_down ht k) (fun a b hab c hc =>
          mem_before.mpr ⟨mem_univ _,(hk a b hab c).trans (mem_before.mp hc).2⟩))
  simp only [Function.comp_apply,state_row] at he
  exact he.trans_eq (g.law.eq (fun z => by rw [common d _ (g.bound _ z.property).2]))

end Sorted
end
end Cycles
