module
public import Bethe.Span
public import Bethe.FaceMask

@[expose] public section
namespace Bethe.Graph.Span
noncomputable section
open Finset Real Cube
open scoped Classical

variable {G : Graph} {m : ℕ} [NeZero m] {σ : G.Sheets m}
  {F : Finset G.E} {g : G.V → Equiv.Perm (Fin m)}

def sect (g : G.V → Equiv.Perm (Fin m)) (i : Fin m) (v : G.V) := (v,g v i)

omit [NeZero m] in
theorem sect_inj (g : G.V → Equiv.Perm (Fin m)) (i : Fin m) :
    Function.Injective (sect (G:=G) g i) :=
  fun _ _ h => congrArg Prod.fst h

def keep (F : Finset G.E) (X : G.E → Fin m → Bool) :=
  (flat X).filter (fun z => z.1 ∈ F)

def rows (F : Finset G.E) (g : G.V → Equiv.Perm (Fin m)) (X : G.E → Fin m → Bool)
    (i : Fin m) (e : G.E) := decide (e ∈ F) && X e (g (G.left e) i)

omit [NeZero m] in
theorem sorted_rows (F : Finset G.E) (g : G.V → Equiv.Perm (Fin m))
    (X : G.E → Fin m → Bool) (i : Fin m) :
    mask (sortRows (rows F g X) i) = F.filter (fun e => i.val < Cube.count (X e)) := by
  ext e
  rw [mem_mask,mem_filter]
  change down (fun j => rows F g X j e) i = true ↔ _
  by_cases he : e ∈ F
  · have hh : (fun j => rows F g X j e) = X e ∘ g (G.left e) := by
      funext j
      simp [rows,he]
    rw [hh,down,column_perm]
    simp [he]
  simp [rows,he,down,Cube.count]

variable (X : G.E → Fin m → Bool) (i : Fin m) (v : G.V)

theorem Aligned.downstairs (h : Aligned σ F g) {z : G.V × Fin m}
    (p : (G.lift σ).conn (keep F X) (sect (G:=G) g i v) z) :
    G.conn (mask (rows F g X i)) v z.1 ∧ z.2 = g z.1 i := by
  let S := fun u : G.V × Fin m => G.conn (mask (rows F g X i)) v u.1 ∧ u.2 = g u.1 i
  apply (p.closed (S:=S) ?_).mp ⟨conn.refl _,rfl⟩
  rintro ⟨e,k⟩ he
  change (e,k) ∈ (flat X).filter (fun z => z.1 ∈ F) at he
  rw [mem_filter,mem_flat] at he
  have heF : e ∈ F := he.2
  have r : σ e k = g (G.right e) i ↔ k = g (G.left e) i := by
    rw [← h e heF,Equiv.apply_eq_iff_eq]
  have step : k = g (G.left e) i → G.conn (mask (rows F g X i)) (G.left e) (G.right e) := by
    intro hk
    apply conn.edge
    rw [mem_mask,rows,← hk]
    simp [heF,he.1]
  exact ⟨fun ⟨pc,a⟩ => ⟨pc.trans (step a),r.mpr a⟩,
    fun ⟨pc,a⟩ => ⟨pc.trans (step (r.mp a)).symm,r.mp a⟩⟩

theorem Aligned.upstairs (h : Aligned σ F g) {u : G.V} (p : G.conn (mask (rows F g X i)) v u) :
    (G.lift σ).conn (keep F X) (sect (G:=G) g i v) (sect (G:=G) g i u) := by
  let S := fun z => (G.lift σ).conn (keep F X) (sect (G:=G) g i v) (sect (G:=G) g i z)
  apply (p.closed (S:=S) ?_).mp (conn.refl _)
  intro e he
  simp [rows] at he
  have hk : (e,g (G.left e) i) ∈ keep F X := by simp [keep,he.1,he.2]
  have p' := conn.edge (G:=G.lift σ) (e:=(e,g (G.left e) i)) hk
  change (G.lift σ).conn (keep F X) (sect (G:=G) g i (G.left e))
    (G.right e,σ e (g (G.left e) i)) at p'
  rw [h e he.1] at p'
  exact ⟨fun a => a.trans p', fun a => a.trans p'.symm⟩

theorem Aligned.comp (h : Aligned σ F g) :
    (G.lift σ).comp (keep F X) (sect (G:=G) g i v) =
      (G.comp (mask (rows F g X i)) v).image (sect (G:=G) g i) := by
  ext z
  rw [mem_comp,mem_image]
  constructor
  · intro p
    have a := h.downstairs X i v p
    exact ⟨z.1,mem_comp.mpr a.1,Prod.ext rfl a.2.symm⟩
  rintro ⟨u,hu,rfl⟩
  exact h.upstairs X i v (mem_comp.mp hu)

end
end Bethe.Graph.Span
