module
public import Cycles.Network
public import Cycles.Component

@[expose] public section
namespace Cycles.Graph
noncomputable section
open Finset Real
open scoped Classical

variable (G : Graph)

/-- The sites for FK are edges. Vertex incidences are unnumbered. -/
abbrev net : Network Unit where
  V := G.E
  A := G.V
  mark _ := ()
  atPort v p e := p = 0 ∧ G.hasEnd e v

abbrev edge (e : G.E) := G.net.var e
abbrev vertex (v : G.V) := G.net.fac v

def step (A : Finset G.E) (v w : G.V) := ∃ e ∈ A, G.hasEnd e v ∧ G.hasEnd e w
def layer (A : Finset G.E) (v : G.V) (l : ℕ) := region (G.step A) v l

variable {G} {A : Finset G.E} {v w : G.V} {e : G.E} {l r K : ℕ}

@[simp] theorem star_iff : e ∈ G.star v ↔ G.hasEnd e v := by simp [star]
@[simp] theorem net_adj : G.net.adj (G.edge e) (G.vertex v) ↔ G.hasEnd e v := by
  change G.net.adj (G.net.var e) (G.net.fac v) ↔ _
  rw [Network.adj_iff,Network.mem_scope]
  exact ⟨fun ⟨_,h⟩ => h.2,fun h => ⟨0,rfl,h⟩⟩

theorem hasEnd.left (e : G.E) : G.hasEnd e (G.left e) := Or.inl rfl
theorem hasEnd.right (e : G.E) : G.hasEnd e (G.right e) := Or.inr rfl
theorem hasEnd.near (h : G.hasEnd e v) : Near G.net.adj (G.edge e) 1 (G.vertex v) :=
  .one (net_adj.mpr h)

theorem step.conn (h : G.step A v w) : G.conn A v w := by
  obtain ⟨e,he,hv,hw⟩ := h
  rcases hv with rfl|rfl <;> rcases hw with rfl|rfl
  · exact .refl _
  · exact conn.edge he
  · exact (conn.edge he).symm
  · exact .refl _

theorem net_path (h : Near (G.step A) v l w) :
    Near G.net.adj (G.vertex v) (2*l) (G.vertex w) := by
  induction h with
  | self => exact .self _
  | hop _ e ih =>
    obtain ⟨_,_,ha,hb⟩ := e
    rw [Nat.mul_succ]
    exact ih.trans ((ha.near.symm G.net.adj_symm).trans hb.near)

@[simp] theorem mem_layer : w ∈ G.layer A v l ↔ Near (G.step A) v l w := mem_region

theorem layer_mono (v : G.V) (A : Finset G.E) (h : l ≤ r) :
    G.layer A v l ⊆ G.layer A v r :=
  fun _ hv => mem_layer.mpr ((mem_layer.mp hv).mono h)

theorem layer_sub (A : Finset G.E) (v : G.V) (l : ℕ) : G.layer A v l ⊆ G.comp A v := by
  intro w hw
  apply mem_comp.mpr
  rw [mem_layer] at hw
  induction hw with
  | self => exact .refl _
  | hop _ e ih => exact ih.trans e.conn

theorem layer_stops (h : G.layer A v (l+1) ⊆ G.layer A v l) :
    G.comp A v ⊆ G.layer A v l := by
  intro w hw
  have he := mem_comp.mp hw
  apply (he.closed (S := fun y => y ∈ G.layer A v l) ?_).mp (mem_layer.mpr (.self _))
  intro e he
  exact ⟨fun x => h (mem_layer.mpr ((mem_layer.mp x).hop
    ⟨e,he,hasEnd.left e,hasEnd.right e⟩)), fun x => h (mem_layer.mpr ((mem_layer.mp x).hop
    ⟨e,he,hasEnd.right e,hasEnd.left e⟩))⟩

theorem layer_growth (h : G.layer A v l ≠ G.comp A v) :
    l < (G.layer A v l).card := by
  induction l with
  | zero => exact card_pos.mpr ⟨_,mem_layer.mpr (.self _)⟩
  | succ l ih =>
    have hm := layer_mono v A (Nat.le_succ l)
    have hn : ¬ G.layer A v (l+1) ⊆ G.layer A v l :=
      fun e => h (Subset.antisymm (layer_sub ..) ((layer_stops e).trans hm))
    have he : G.layer A v l ≠ G.comp A v := fun e =>
      hn ((layer_sub ..).trans (by rw [e]))
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih he) (card_lt_card ⟨hm,hn⟩))

theorem layer_exact (h : (G.layer A v K).card ≤ K) :
    G.layer A v K = G.comp A v := by
  by_contra e
  exact (not_lt.mpr h) (layer_growth e)

theorem cut_zero {a : ℕ} (hk : 0 < K) (h : K ≤ a) : cut K a = 0 := by
  refine max_eq_right (sub_nonpos.mpr ((one_le_div (by exact_mod_cast hk : (0:ℝ) < K)).mpr ?_))
  exact_mod_cast h

theorem cut_layer (hk : 0 < K) (A : Finset G.E) (v : G.V) :
    cut K (G.comp A v).card = cut K (G.layer A v K).card := by
  rcases le_total (G.layer A v K).card K with h|h
  · rw [layer_exact h]
  rw [cut_zero hk h,cut_zero hk (h.trans (card_le_card (layer_sub ..)))]

theorem layer_size (h : (G.comp A v).card ≤ K) : G.layer A v K = G.comp A v :=
  layer_exact ((card_le_card (layer_sub ..)).trans h)

theorem layer_pos (A : Finset G.E) (v : G.V) (K : ℕ) : 0 < (G.layer A v K).card :=
  card_pos.mpr ⟨v,mem_layer.mpr (.self _)⟩

/-- Reciprocal component size, truncated above K. -/
def reciprocal (G : Graph) (A : Finset G.E) (v : G.V) (K : ℕ) : ℝ :=
  if (G.layer A v K).card ≤ K then 1 / ((G.layer A v K).card : ℝ) else 0

theorem reciprocal_bound (A : Finset G.E) (v : G.V) (K : ℕ) :
    G.reciprocal A v K ∈ Set.Icc (0:ℝ) 1 := by
  unfold reciprocal
  split
  · exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
      (by exact_mod_cast layer_pos A v K) |>.trans_eq (by norm_num)⟩
  · exact ⟨le_rfl,zero_le_one⟩

theorem reciprocal_err (A : Finset G.E) (v : G.V) (K : ℕ) (hk : 0 < K) :
    (1:ℝ) / (G.comp A v).card - G.reciprocal A v K ∈ Set.Icc (0:ℝ) (1/K) := by
  unfold reciprocal
  split
  next h =>
    rw [layer_exact h,sub_self]
    exact ⟨le_rfl,by positivity⟩
  next h =>
    rw [sub_zero]
    have le := (le_of_not_ge h).trans (card_le_card (layer_sub A v K))
    exact ⟨by positivity,one_div_le_one_div_of_le (by exact_mod_cast hk) (by exact_mod_cast le)⟩

end
end Cycles.Graph
