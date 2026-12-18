import TypedOutputs
open Selection Sockets Finset Filter Real Topology
noncomputable section
namespace Codes.Simple
open scoped Classical
variable {Y : Type} {n k : ℕ} {tag : Fin k → Y}


abbrev Pair (n k : ℕ) := Fin n × Fin k × Fin k

def clean (e : Design n tag) (p : Pair n k) : Prop :=
  p.2.1 ≠ p.2.2 → (e.val (p.1,p.2.1)).1 ≠ (e.val (p.1,p.2.2)).1

def avoid (tag : Fin k → Y) (A : Finset (Pair n k)) :=
  univ.filter (fun e : Design n tag => ∀ p ∈ A, clean e p)

def forbidden (e : Design n tag) (r : Fin n) :=
  (univ : Finset (Fin k × Fin k)).image
    (fun ij => (e.val.symm ((e.val (r,ij.1)).1,ij.2)).1)

theorem forbidden_size (e : Design n tag) (r : Fin n) :
    (forbidden e r).card ≤ k*k :=
  card_image_le.trans (by simp)

theorem safe (e : Design n tag) {r s : Fin n} (hs : s ∉ forbidden e r) (i j : Fin k) :
    (e.val (r,i)).1 ≠ (e.val (s,j)).1 := by
  intro he
  apply hs
  refine mem_image.mpr ⟨(i,(e.val (s,j)).2),mem_univ _,?_⟩
  simp only [he,Prod.mk.eta,Equiv.symm_apply_apply]

def toggle (e : Design n tag) (p : Pair n k) (s : Fin n) : Design n tag :=
  e * trade (t:=kind n tag) (x:=(p.1,p.2.1)) (y:=(s,p.2.1)) rfl

theorem undo (e : Design n tag) (p : Pair n k) (s : Fin n) :
    toggle (toggle e p s) p s = e := by
  apply deck_ext
  intro z
  change e.val (Equiv.swap (p.1,p.2.1) (s,p.2.1)
    (Equiv.swap (p.1,p.2.1) (s,p.2.1) z)) = e.val z
  simp

theorem keeps_clean (e : Design n tag) (p : Pair n k) {s : Fin n} (hs : s ∉ forbidden e p.1)
    {q : Pair n k} (h : clean e q) : clean (toggle e p s) q := by
  obtain ⟨r,i,j⟩ := p
  obtain ⟨t,a,b⟩ := q
  change s ∉ forbidden e r at hs
  have hn : r ≠ s := fun h => safe e hs i i (by rw [h])
  intro hab
  change ((e * trade (t:=kind n tag) (x:=(r,i)) (y:=(s,i)) rfl).val (t,a)).1 ≠
    ((e * trade (t:=kind n tag) (x:=(r,i)) (y:=(s,i)) rfl).val (t,b)).1
  change (e.val (Equiv.swap (r,i) (s,i) (t,a))).1 ≠ (e.val (Equiv.swap (r,i) (s,i) (t,b))).1
  have hx := h hab
  change (e.val (t,a)).1 ≠ (e.val (t,b)).1 at hx
  by_cases h1 : t=r
  · subst t
    by_cases h2 : a=i
    · subst a
      rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne (by simp [Ne.symm hab]) (by simp [hn])]
      exact (safe e hs b i).symm
    by_cases h3 : b=i
    · subst b
      rw [Equiv.swap_apply_of_ne_of_ne (by simp [h2]) (by simp [hn]),Equiv.swap_apply_left]
      exact safe e hs a i
    rw [Equiv.swap_apply_of_ne_of_ne (by simp [h2]) (by simp [hn]),Equiv.swap_apply_of_ne_of_ne (by simp [h3]) (by simp [hn])]
    exact hx
  by_cases h2 : t=s
  · subst t
    by_cases h3 : a=i
    · subst a
      rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne (by simp [h1]) (by simp [Ne.symm hab])]
      exact safe e hs i b
    by_cases h4 : b=i
    · subst b
      rw [Equiv.swap_apply_of_ne_of_ne (by simp [h1]) (by simp [h3]),Equiv.swap_apply_right]
      exact (safe e hs i a).symm
    rw [Equiv.swap_apply_of_ne_of_ne (by simp [h1]) (by simp [h3]),Equiv.swap_apply_of_ne_of_ne (by simp [h1]) (by simp [h4])]
    exact hx
  rw [Equiv.swap_apply_of_ne_of_ne (by simp [h1]) (by simp [h2]),Equiv.swap_apply_of_ne_of_ne (by simp [h1]) (by simp [h2])]
  exact hx

theorem recovered (e : Design n tag) (p : Pair n k) (s : Fin n) (h : ¬ clean e p) :
    (toggle e p s).val (s,p.2.1) =
    (((toggle e p s).val (p.1,p.2.2)).1,(e.val (p.1,p.2.1)).2) := by
  unfold clean at h
  push Not at h
  change e.val (Equiv.swap (p.1,p.2.1) (s,p.2.1) (s,p.2.1)) =
    ((e.val (Equiv.swap (p.1,p.2.1) (s,p.2.1) (p.1,p.2.2))).1,(e.val (p.1,p.2.1)).2)
  rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne (by simp [Ne.symm h.1]) (by simp [Ne.symm h.1])]
  rw [← h.2]
end Codes.Simple
