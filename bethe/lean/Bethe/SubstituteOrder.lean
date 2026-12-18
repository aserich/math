module
public import Bethe.SubstituteScore

@[expose] public section
namespace Bethe.Tree.Omit
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T : Tree} {N n r i j R : ℕ} {a b c W t : ℝ} {x y : T.V → ℝ}
    {v : T.V} {A B : T.Omit N}

theorem link_sort (hab : B.includes A) (hc : 0 < c) (hW : T.Bounded W)
    (hx : T.Trial c x) (hy : T.Trial c y) (hi : i ∈ T.ports v) :
    A.link c W x v i + B.link c W y v i ≤
      A.link c W (x ⊓ y) v i + B.link c W (x ⊔ y) v i := by
  by_cases ha : A.drop v i
  · simp only [link,ite_eq_left ha,ite_eq_left (hab v i hi ha),Pi.inf_apply,Pi.sup_apply]
    have he (v : T.V) : x v ⊓ y v + (x v ⊔ y v) = x v + y v := min_add_max _ _
    rw [← mul_add,← mul_add,add_add_add_comm (x v ⊓ y v) _ (x v ⊔ y v),he,he,add_add_add_comm]
  have hs := hx.edge_max hy hc v i
  simp only [link,ite_eq_right ha]
  by_cases hb : B.drop v i
  · simp only [ite_eq_left hb]
    have hp := pays_more hc hW hy (hx.maximum hy) le_sup_right v i
    linarith only [hs,hp]
  simp only [ite_eq_right hb]
  exact hs.trans_eq (add_comm _ _)

theorem score_sort (hab : B.includes A) (hc : 0 < c) (hW : T.Bounded W)
    (hx : T.Trial c x) (hy : T.Trial c y) (v : T.V) :
    A.localScore c W x v + B.localScore c W y v ≤
      A.localScore c W (x ⊓ y) v + B.localScore c W (x ⊔ y) v := by
  have he := sum_le_sum (s:=T.ports v) (fun _ hi => link_sort hab hc hW hx hy hi)
  rw [sum_add_distrib,sum_add_distrib] at he
  unfold localScore star
  linarith only [he,hx.vertex_max hy v]

theorem value_sort (hab : B.includes A) (hc : 0 < c) (hW : T.Bounded W) (hf : T.FiniteMean)
    (hx : T.Trial c x) (hy : T.Trial c y) :
    (A.net c W).value c x + (B.net c W).value c y ≤
      (A.net c W).value c (x ⊓ y) + (B.net c W).value c (x ⊔ y) := by
  erw [A.value_eq hc hW hf hx,B.value_eq hc hW hf hy,
    A.value_eq hc hW hf (hx.minimum hy),B.value_eq hc hW hf (hx.maximum hy),
    ← integral_add (A.score_int hc hW hf hx) (B.score_int hc hW hf hy),
    ← integral_add (A.score_int hc hW hf (hx.minimum hy)) (B.score_int hc hW hf (hx.maximum hy))]
  exact integral_mono ((A.score_int hc hW hf hx).add (B.score_int hc hW hf hy))
    ((A.score_int hc hW hf (hx.minimum hy)).add (B.score_int hc hW hf (hx.maximum hy)))
      (score_sort hab hc hW hx hy)

theorem greater (hab : B.includes A) (hc : 0 < c) (hW : T.Bounded W) (hf : T.FiniteMean)
    (hx : (A.net c W).Wins c x) (hy : (B.net c W).Greatest c y) :
    x ≤ᵐ[T.μ] y := by
  have hx' := A.original hx.1
  have hy' := B.original hy.1.1
  have ht := B.trial (hx'.maximum hy') W
  have hs : (B.net c W).Wins c (x ⊔ y) := by
    refine ⟨ht,(ht.achieves_iff hc (B.bounded hW c) (B.finite hf _ _)).mpr ?_⟩
    have hh := (A.trial (hx'.minimum hy') W).le hc (A.bounded hW c) (A.finite hf _ _)
    linarith! only [hh,value_sort hab hc hW hf hx' hy',
      hx.best hc (A.bounded hW c) (A.finite hf _ _),
      hy.1.value hc (B.bounded hW c) (B.finite hf _ _)]
  exact (hy.2 _ hs).mono fun _ he => le_sup_left.trans he

end
end Bethe.Tree.Omit
