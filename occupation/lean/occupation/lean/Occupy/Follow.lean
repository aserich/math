module
public import Occupy.Orient

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {n d m k l h L M j : ℕ}
variable {T U V : Pattern n d m k} {a b : Edge n d m k}
variable {X : Rep n d m k l} {D : Rep n d m k h}

namespace Rep

theorem eq_of_data {Y : Rep n d m k l} (hv : ∀ i, X.v i = Y.v i) (hu : ∀ i, X.u i = Y.u i)
    (hx : ∀ i, X.x i = Y.x i) (hy : ∀ i, X.y i = Y.y i)
    (hz : ∀ i, X.z i = Y.z i) (hw : ∀ i, X.w i = Y.w i) : X = Y := by
  funext i
  exact Prod.ext (Prod.ext (hv i) (Prod.ext (hx i) (hy i)))
    (Prod.ext (hu i) (Prod.ext (hz i) (hw i)))

variable [NeZero l] [NeZero h]
theorem Sane.follow (H : X.Sane) (G : D.Sane) (Ht : Thin T) (hs : X.edges ⊆ T)
    (hg : D.edges ⊆ T) (ha : X.out 0 = D.out 0) (i : ℕ) :
    X.out i = D.out i ∧ X.back i = D.back i := by
  have step (i : ℕ) (h : X.out i = D.out i) : X.back i = D.back i :=
    Ht.right _ (hs (X.out_mem i)) _ (hs (X.back_mem i)) _ (hg (D.back_mem i)) rfl
      (by rw [h]; rfl) (H.ne _ _) (by rw [h]; exact G.ne _ _)
  have he (i : ℕ) : X.out i = D.out i := by
    induction i with
    | zero => simpa
    | succ i ih =>
      have h := step i ih
      rw [Nat.cast_succ,Nat.cast_succ]
      exact Ht.left _ (hs (X.back_mem i)) _ (hs (X.out_mem _)) _ (hg (D.out_mem _))
        rfl (by rw [h]; rfl) (H.ne _ _).symm (by rw [h]; exact (G.ne _ _).symm)
  exact ⟨he i,step i (he i)⟩

theorem Sane.contained (H : X.Sane) (G : D.Sane) (Ht : Thin T) (hs : X.edges ⊆ T)
    (hg : D.edges ⊆ T) (ha : X.out 0 = D.out 0) : X.edges ⊆ D.edges := by
  intro p hp
  obtain ⟨i,hi⟩ := mem_edges.mp hp
  have h := H.follow G Ht hs hg ha i.val
  rw [ZMod.natCast_zmod_val] at h
  exact mem_edges.mpr ⟨i.val,hi.imp (fun a => h.1.symm.trans a) (fun a => h.2.symm.trans a)⟩

theorem Sane.shared (H : X.Sane) (G : D.Sane) (Ht : Thin T) (hs : X.edges ⊆ T)
    (hg : D.edges ⊆ T) (ha : ¬apart X.edges D.edges) : X.edges = D.edges := by
  unfold apart at ha
  push Not at ha
  obtain ⟨p,hp,q,hq,hn⟩ := ha
  have hh : p.1.1 = q.1.1 ∨ p.2.1 = q.2.1 := by tauto
  have hu := G.full Ht hg (hs hp) hq hh
  obtain ⟨X',hx,ex,ax⟩ := H.orient hp
  obtain ⟨D',hd,ed,ad⟩ := G.orient hu
  rw [← ex] at hs ⊢
  rw [← ed] at hg ⊢
  exact Subset.antisymm (hx.contained hd Ht hs hg (ax.trans ad.symm))
    (hd.contained hx Ht hg hs (ad.trans ax.symm))

theorem Sane.unique {Y : Rep n d m k l} (H : X.Sane) (G : Y.Sane)
    (he : X.edges = Y.edges) (ha : X.out 0 = Y.out 0) : X = Y := by
  have h (i : ZMod l) : X.out i = Y.out i ∧ X.back i = Y.back i := by
    simpa using H.follow G H.thin (Subset.refl _) (by rw [he]) ha i.val
  have g (i : ZMod l) : X.y i = Y.y i := by
    simpa [back] using congrArg (fun p => p.1.2) (h (i-1)).2
  exact eq_of_data (fun i => congrArg (fun p => p.1.1) (h i).1)
    (fun i => congrArg (fun p => p.2.1) (h i).1)
    (fun i => congrArg (fun p => p.1.2) (h i).1) g
    (fun i => congrArg (fun p => p.2.2) (h i).1)
    (fun i => congrArg (fun p => p.2.2) (h i).2)
end Rep
end
end Occupy
