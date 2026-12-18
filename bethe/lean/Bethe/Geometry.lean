module
public import Bethe.Near
public import Bethe.Component

@[expose] public section
namespace Bethe.Graph
noncomputable section
open Finset Real
open scoped Classical

variable (G : Graph)

def touch (e : G.E) (v : G.V) := G.left e = v ∨ G.right e = v
def link (e : G.E) (v u : G.V) := (G.left e = v ∧ G.right e = u) ∨
  (G.left e = u ∧ G.right e = v)
def adj (v u : G.V) := ∃ e, G.link e v u
abbrev close (v : G.V) (r : ℕ) (u : G.V) := Near G.adj v r u
def ball (v : G.V) (r : ℕ) := region G.adj v r

def inner (S : Finset G.V) := univ.filter fun e => G.left e ∈ S ∧ G.right e ∈ S
def incident (v : G.V) := univ.filter fun e => G.touch e v

/-- The induced forest criterion allows arbitrary loop and edge multiplicities. -/
def Forest (S : Finset G.V) := ∀ T ⊆ S, T.Nonempty → (G.inner T).card < T.card
def Bad (r : ℕ) (v : G.V) := ¬ G.Forest (G.ball v r)
def bad (r : ℕ) := univ.filter (G.Bad r)
def badN (r : ℕ) : ℝ := (G.bad r).card
def GirthAtLeast (g : ℕ) := ∀ S : Finset G.V, S.Nonempty → S.card < g → (G.inner S).card < S.card
def Tree := (∀ u v, G.conn univ u v) ∧ G.Forest univ

variable {G : Graph} {A B F : Finset G.E} {e f : G.E} {v u z : G.V}
  {S T : Finset G.V} {r s d g : ℕ}


@[simp] theorem mem_inner : e ∈ G.inner S ↔ G.left e ∈ S ∧ G.right e ∈ S := by simp [inner]
@[simp] theorem mem_incident : e ∈ G.incident v ↔ G.touch e v := by simp [incident]
@[simp] theorem mem_ball : u ∈ G.ball v r ↔ G.close v r u := mem_region
@[simp] theorem mem_bad : v ∈ G.bad r ↔ G.Bad r v := by simp [bad]

theorem adjacent (e : G.E) : G.adj (G.left e) (G.right e) := ⟨e,Or.inl ⟨rfl,rfl⟩⟩
theorem adj_symm (v u : G.V) (h : G.adj v u) : G.adj u v := by
  obtain ⟨e,h⟩ := h
  exact ⟨e,Or.symm h⟩

theorem close_symm (h : G.close v r u) : G.close u r v := h.symm adj_symm

theorem close_inc (e : G.E) (h : G.touch e v) (h' : G.touch e u) : G.close v 1 u := by
  rcases h with rfl|rfl <;> rcases h' with rfl|rfl
  · exact .self _
  · exact Near.one (adjacent _)
  · exact Near.one (adj_symm _ _ (adjacent _))
  exact .self _

theorem in_ball (v : G.V) (r : ℕ) : v ∈ G.ball v r := mem_ball.mpr (.self _)

theorem ball_sub (h : G.close v s u) {k : ℕ} (hs : s+k ≤ r) : G.ball u k ⊆ G.ball v r :=
  fun _ hh => mem_ball.mpr ((h.trans (mem_ball.mp hh)).mono hs)

theorem Forest.sub (h : G.Forest S) (ht : T ⊆ S) : G.Forest T :=
  fun _ h1 h2 => h _ (Subset.trans h1 ht) h2

theorem Tree.clear (h : G.Tree) (r : ℕ) : G.bad r = ∅ := by
  apply eq_empty_of_forall_notMem
  exact fun _ hv => (mem_bad.mp hv) (h.2.sub (subset_univ _))

theorem inc_pos : 0 < G.inc v e ↔ G.touch e v := by
  unfold inc touch; split_ifs <;> simp_all

theorem incident_le (v : G.V) : (G.incident v).card ≤ G.degree v := by
  rw [degree]
  calc
    _ = ∑ _ ∈ G.incident v, (1:ℕ) := by simp
    _ ≤ ∑ e ∈ G.incident v, G.inc v e :=
      sum_le_sum fun _ h => inc_pos.mpr (mem_incident.mp h)
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

def other (v : G.V) (e : G.E) := if G.left e = v then G.right e else G.left e
theorem adj.other {v u : G.V} (h : G.adj v u) :
    ∃ e ∈ G.incident v, Graph.other v e = u := by
  obtain ⟨e,⟨hl,hr⟩|⟨hl,hr⟩⟩ := h
  · exact ⟨e,mem_incident.mpr (Or.inl hl),by simp [Graph.other,hl,hr]⟩
  exact ⟨e,mem_incident.mpr (Or.inr hr),by unfold Graph.other; split <;> grind⟩

theorem ball_bound (hd : G.bounded d) (v : G.V) (r : ℕ) :
    (G.ball v r).card ≤ (d+1)^r := by
  induction r with
  | zero =>
    rw [pow_zero]
    exact (card_le_card (show G.ball v 0 ⊆ {v} from fun u h =>
      mem_singleton.mpr (mem_ball.mp h).zero.symm)).trans_eq (card_singleton _)
  | succ r ih =>
    let N (u : G.V) := insert u ((G.incident u).image (other u))
    have hn (u : G.V) : (N u).card ≤ d+1 :=
      (card_insert_le ..).trans (Nat.add_le_add_right
        (card_image_le.trans ((incident_le _).trans (hd _))) _)
    have hs : G.ball v (r+1) ⊆ (G.ball v r).biUnion N := by
      intro u hu
      cases mem_ball.mp hu with
      | self => exact mem_biUnion.mpr ⟨v,in_ball _ _,mem_insert_self ..⟩
      | hop h e =>
        obtain ⟨f,hf,rfl⟩ := adj.other e
        exact mem_biUnion.mpr ⟨_,mem_ball.mpr h,mem_insert_of_mem (mem_image_of_mem _ hf)⟩
    refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
    apply le_trans (sum_le_sum fun u _ => hn u)
    rw [sum_const,smul_eq_mul,pow_succ]
    exact Nat.mul_le_mul_right _ ih

theorem inner_mono (h : S ⊆ T) : G.inner S ⊆ G.inner T := by
  intro e he
  exact mem_inner.mpr ⟨h (mem_inner.mp he).1,h (mem_inner.mp he).2⟩

theorem inner_bound (hd : G.bounded d) (S : Finset G.V) :
    (G.inner S).card ≤ S.card * d := by
  have hs : G.inner S ⊆ S.biUnion G.incident :=
    fun e h => mem_biUnion.mpr ⟨_,(mem_inner.mp h).1,mem_incident.mpr (Or.inl rfl)⟩
  exact (card_le_card hs).trans (card_biUnion_le.trans
    ((sum_le_sum fun v _ => (incident_le v).trans (hd v)).trans_eq (by rw [sum_const,smul_eq_mul])))

theorem badN_nn (G : Graph) (r : ℕ) : 0 ≤ G.badN r := by unfold badN; positivity

end
end Bethe.Graph
