module
public import Sockets.Product

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S : Type} {L K M N : Rate S} {a b d : ℝ} {u v : S → ℝ}

variable {k : ℕ} {D E : Fin k → Rate S}

variable [Fintype S] {p : Dist S} {μ ν : Trial S} {i j : Fin k}

def single (p : Dist S) (L : Rate S) (D : Fin k → Rate S) :=
  gain (L ⋆ₛ stack D) p

def hole (p : Dist S) (L : Rate S) (D : Fin k → Rate S) (i : Fin k) :=
  out p (L ⋆ₛ stack (omitAt D i))

omit [Fintype S] in
theorem stack_update_chan (h : ∀ i, Chan (D i) b) (r : Chan K b) (i j : Fin k) :
    Chan (Function.update D i K j) b := by
  by_cases e : j = i
  · rw [e,Function.update_self]
    exact r
  rw [Function.update_of_ne e]
  exact h j

theorem single_at (l : Chan L a) (hb : 1 ≤ b) (h : ∀ i, Chan (D i) b)
    (r : Chan K b) (p : Dist S) (i : Fin k) :
    single p L (Function.update D i K) =
      single p L (omitAt D i) + av (hole p L D i) (gain K) := by
  unfold single hole
  rw [same_gain (same_left L (stack_at hb h r i)) p, ← together_assoc,
    (l.both (stack_chan hb (omit_chan hb h i))).chain r]

theorem single_change (l : Chan L a) (hb : 1 ≤ b) (h : ∀ i, Chan (D i) b)
    (r : Chan K b) (p : Dist S) (i : Fin k) :
    single p L (Function.update D i K) - single p L D =
      av (hole p L D i) (gain K) - av (hole p L D i) (gain (D i)) := by
  have he := single_at l hb h (h i) p i
  rw [Function.update_eq_self] at he
  rw [single_at l hb h r p i,he,add_sub_add_left_eq_sub]

theorem hole_bary (l : Chan L a) (hb : 1 ≤ b) (h : ∀ i, Chan (D i) b)
    (p : Dist S) (i : Fin k) : Bary p (hole p L D i) :=
  (l.both (stack_chan hb (omit_chan hb h i))).bary p

theorem hole_mono (l : Chan L a) (hb : 1 ≤ b) (h : ∀ i, Chan (D i) b)
    (r : ∀ i, Chan (E i) b) (ho : ∀ i, Finer (D i) (E i)) (p : Dist S) (i : Fin k) :
    Below (hole p L D i) (hole p L E i) := by
  have hh := omit_chan hb h i
  have hr := omit_chan hb r i
  have hc := stack_chan hb hh
  have hd := stack_chan hb hr
  exact compare_out (l.both hc) (l.both hd)
    (compare_left hc hd l (stack_order hb hb hh hr (omit_order ho i))) p

omit [Fintype S] in
theorem patch_chan (h : ∀ i, Chan (D i) b) (r : ∀ i, Chan (E i) b)
    (s : Finset (Fin k)) (i : Fin k) : Chan (patch D E s i) b := by
  unfold patch
  split
  · exact r i
  exact h i

theorem single_tangent (l : Chan L a) (hb : 1 ≤ b) (h : ∀ i, Chan (D i) b)
    (r : ∀ i, Chan (E i) b)
    (ho : (∀ i, Finer (D i) (E i)) ∨ (∀ i, Finer (E i) (D i))) (p : Dist S) :
    ∑ i, (av (hole p L D i) (gain (E i)) - av (hole p L D i) (gain (D i))) ≤
      single p L E - single p L D := by
  suffices hh : ∀ s : Finset (Fin k), ∀ i ∉ s,
      av (hole p L D i) (gain (E i)) - av (hole p L D i) (gain (D i)) ≤
      single p L (Function.update (patch D E s) i (E i)) - single p L (patch D E s) by
    simpa only [patch_all] using patch_lower D E (single p L)
      (fun i => av (hole p L D i) (gain (E i)) - av (hole p L D i) (gain (D i))) hh univ
  intro s i hi
  have hs := patch_chan h r s
  rw [single_change l hb hs (r i),patch_mem D E hi]
  rcases ho with ho|ho
  · have hx (j) : Finer (D j) (patch D E s j) := by
      unfold patch
      split
      · exact ho j
      exact Finer.refl _
    exact (ho i).av_gain (h i).toRegular (r i).toRegular (hole_mono l hb h hs hx p i)
  have hx (j) : Finer (patch D E s j) (D j) := by
    unfold patch
    split
    · exact ho j
    exact Finer.refl _
  have ht := (ho i).av_gain (r i).toRegular (h i).toRegular (hole_mono l hb hs h hx p i)
  linarith

variable {Z : Type} [TopologicalSpace Z] {G : Z → Fin k → Rate S}

theorem single_ct (l : Chan L a) (p : Dist S) (r : ∀ i, Varies fun z => G z i) :
    Continuous fun z => single p L (G z) := by
  exact varying_gain (G := fun z => L ⋆ₛ stack (G z))
    (both_var (G := fun _ => L) (H := fun z => stack (G z)) l.fixed
      (stack_var (G := G) r)) continuous_const

theorem hole_ct (l : Chan L a) (hb : 1 ≤ b) (p : Dist S)
    (h : ∀ z i, Chan (G z i) b) (r : ∀ i, Varies fun z => G z i) (j : Fin k) :
    Continuous fun z => hole p L (G z) j := by
  have hh (i : Fin k) : Varies fun z => omitAt (G z) j i := by
    by_cases e : i = j
    · simp only [e,omitAt,Function.update_self]
      exact (skip_chan hb).fixed
    simp only [omitAt,Function.update_of_ne e]
    exact r i
  exact varying_out (G := fun z => L ⋆ₛ stack (omitAt (G z) j))
    (both_var (G := fun _ => L) (H := fun z => stack (omitAt (G z) j)) l.fixed
      (stack_var (G := fun z => omitAt (G z) j) hh))
    (fun z => l.both (stack_chan hb (omit_chan hb (h z) j))) continuous_const
end
end Sockets

