module
public import Bethe.IndexedDistribution
public import Bethe.OrderValues

@[expose] public section
namespace Bethe.Net.Bond
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}

variable {l m : List ℕ} {d : Option ℕ} {z : Hue}
variable {u : Tape} {w : Labels.Ω} {L : Law c W} {r : ℕ}


/-! Change the origin of the product-label coupling. A path from a new
root either goes forward, stops at the old root or crosses back through
it. This works at every input and does not condition on distinct labels. -/

def token (L : Law c W) (a : Net c W) (z : Hue) (i j : ℕ) :=
  L.tree.letter (a.seen z i) (a.rank z i j)

theorem token_flip (L : Law c W) (z : Hue) (hj : j ∈ a.near i) :
    token L a z j i = (token L a z i j).swap := by
  change (a.rank z j i,a.back z j (a.rank z j i)) =
    (a.back z i (a.rank z i j),a.rank z i j)
  rw [back_rank z hj,back_rank z (a.sym _ _ hj)]

theorem distinct_token (L : Law c W) (z : Hue) (hj : j ∈ a.near i) (hk : k ∈ a.near i)
    (h : k ≠ j) : token L a z i k ≠ token L a z i j :=
  fun e => h (a.rank_inj z i hk hj (congrArg Prod.fst e))

def spelling (L : Law c W) (a : Net c W) (z : Hue) (i : ℕ) (l : List ℕ) :=
  L.bare.edgeWord (a.seen z i) (a.encode z i l)

theorem spell_cons (L : Law c W) (z : Hue) (hj : j ∈ a.near i) (l : List ℕ) :
    spelling L a z i (j::l) = token L a z i j :: spelling L a z j l := by
  change token L a z i j :: L.bare.edgeWord ((a.seen z i).shift (a.rank z i j))
    (a.encode z j l) = _
  rw [State.step_to z hj]
  rfl

theorem spell_single (L : Law c W) (z : Hue) (hj : j ∈ a.near i) :
    spelling L a z i [j] = [token L a z i j] := by
  rw [spell_cons L z hj]
  rfl

theorem Linked.read (h : Linked L a z i u w) (hj : j ∈ a.near i) :
    w [token L a z i j] = u (key i j) := by
  rw [← spell_single L z hj]
  exact h ⟨[j],⟨hj,nofun,trivial⟩,by simp⟩

theorem of_spell
    (h : ∀ l : List ℕ, ∀ j, Reduced a.near i none (l++[j]) →
        w (spelling L a z i (l++[j])) = u (key (l.getLastD i) j)) :
    Linked L a z i u w := by
  rintro ⟨l,hl,he⟩
  induction l using List.reverseRecOn with
  | nil => exact (he rfl).elim
  | append_singleton m j _ =>
    simpa [addr,whereAt,spelling,List.getLastD_concat] using h m j hl

theorem Linked.shift (h : Linked L a z i u w) (hj : j ∈ a.near i) :
    Linked L a z j u (Address.shift (token L a z i j) w) := by
  apply of_spell
  intro l t hl
  have hi := a.sym _ _ hj
  change w (Address.jump _ _) = _
  by_cases hn : Tree.avoids i (l++[t])
  · have hm : Reduced a.near i none (j::l++[t]) :=
      ⟨hj,nofun,(reduced_iff ..).mpr ⟨hl,hn⟩⟩
    have hh : w (spelling L a z i (j::(l++[t]))) = u (key (l.getLastD j) t) := by
      simpa only [List.cons_append,List.getLastD_cons,spelling] using h.last (l:=j::l) (j:=t) hm
    rw [spell_cons L z hj] at hh
    rw [← hh]
    congr 1
    generalize he : l ++ [t] = m at hl hn ⊢
    cases m with
    | nil => simp at he
    | cons k m =>
      rw [spell_cons L z hl.1,Address.jump_forward]
      rw [← token_flip L z hj]
      exact distinct_token L z hi hl.1 hn
  cases l with
  | nil =>
    have he : t = i := by simpa [Tree.avoids] using hn
    subst t
    rw [List.nil_append,spell_single L z hi,token_flip L z hj,Address.jump_back,h.read hj]
    exact congrArg u (key_symm _ _)
  | cons k l =>
    have he : k = i := by simpa [Tree.avoids] using hn
    subst k
    rw [List.cons_append,Reduced,reduced_iff] at hl
    have hh := h.last (l:=l) (j:=t) hl.2.2.1
    rw [List.cons_append,spell_cons L z hi,token_flip L z hj,List.getLastD_cons]
    refine Eq.trans (congrArg w ?_) hh
    change Address.jump _ _ = spelling L a z i (l++[t])
    have hn' := hl.2.2.2
    have hr := hl.2.2.1
    generalize he : l++[t] = m at hn' hr ⊢
    cases m with
    | nil => simp at he
    | cons k m =>
      rw [spell_cons L z hr.1,Address.jump,ite_eq_left rfl]
      exact ite_eq_right (distinct_token L z hj hr.1 hn')

end
end Bethe.Net.Bond
