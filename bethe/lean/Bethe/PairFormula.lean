module
public import Bethe.PairScore

@[expose] public section
namespace Bethe.Net.Bond
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}

variable {l m : List ℕ} {d : Option ℕ} {z : Hue}
variable {u : Tape} {w : Labels.Ω} {L : Law c W} {r : ℕ}


open OrderBall
variable (h : Linked L a z i u w) (R : Rule r)

include h
theorem Linked.weight_total :
    (R.run L.tree).opened.fieldSum (a.seen z i,w) =
      Direct.total (Direct.observed R ((a,i),u)) := by
  let T := (R.run L.tree).opened
  let f : T.V → ℝ≥0∞ := fun x => ENNReal.ofReal (T.b x)
  refine (T.sum_vertices f (a.seen z i,w)).symm.trans ?_
  refine Eq.trans ?_ ((h.cluster R).tsum_eq (fun j => ENNReal.ofReal (a.b j.val)))
  exact tsum_congr fun t => congrArg ENNReal.ofReal (h.b_at R t)

theorem Linked.vertex :
    (R.run L.tree).gain c (a.seen z i,w) = Direct.vertex R ((a,i),u) := by
  have he : (R.run L.tree).opened.size (a.seen z i,w) =
      volume (Direct.observed R ((a,i),u)) :=
    ((R.run L.tree).opened.vertex_count _).trans
      (congrArg (fun n : ℕ∞ => (n:ℝ≥0∞)) (ENat.card_congr (h.cluster R)))
  unfold Tree.Decision.gain Tree.correction Tree.reciprocal
  rw [h.weight_total R,he]
  rfl

theorem Linked.incident :
    L.tree.seeds.star (R.run L.tree).pay (a.seen z i,w) = Direct.incident R ((a,i),u) := by
  change (∑ p ∈ (a.near i).image (a.rank z i),
    reward (a.weight z i p) ((R.run L.tree).p (a.seen z i,w) p)) = _
  rw [sum_image (a.rank_inj z i)]
  refine sum_congr rfl fun j hj => ?_
  rw [weight_rank z hj,h.probability R hj]
omit h

namespace Direct

theorem value_eq (L : Law c W) :
    (R.run L.tree).extended c = V R L := by
  have hg : Measurable ((R.run L.tree).gain c) :=
    (L.tree.mb.comp measurable_fst).add ((R.run L.tree).opened.mcorrection c)
  have he := L.tree.seeds.mstar (R.run L.tree).mpay
  unfold Tree.Decision.extended V Tree.extendedPair Tree.edgeLoss
  exact congrArg₂ (fun (t : ℝ) (s : ℝ≥0∞) => (t:EReal) - s)
    (expectation (L:=L) hg (mvertex R) (fun _ _ _ _ _ h => h.vertex R))
    (law_transfer (L:=L) ((he.div_const 2).neg.ennreal_ofReal)
      (((mincident R).div_const 2).neg.ennreal_ofReal)
        (fun _ _ _ _ _ h => congrArg (fun t => ENNReal.ofReal (-(t/2))) (h.incident R)))

theorem real_score (L : Law c W) (he : Integrable (incident R) (experiment L)) :
    V R L = (((∫ v, vertex R v ∂experiment L) +
      (∫ v, incident R v ∂experiment L)/2 : ℝ) : EReal) :=
  Tree.extendedPair_real _ he (incident_nonpos R)

theorem infinite_loss (L : Law c W) (he : ¬ Integrable (incident R) (experiment L)) :
    V R L = ⊥ :=
  Tree.extendedPair_bottom _ (mincident R) (incident_nonpos R) he

def values (L : Law c W) := {y : EReal | ∃ s, ∃ P : Rule s, y = V P L}

theorem values_eq (L : Law c W) : values L = OrderBall.values L.tree c := by
  ext y
  simp only [values,OrderBall.values,Set.mem_ofPred,value_eq]

/-- Theorem 2 with labels indexed by unordered pairs of original vertices,
taking the component directly in the retained graph. This includes the
scores with divergent expected loss and requires no mean degree bound. -/
theorem formula (L : Law c W) (hc : 0 < c) : sSup (values L) = L.bethe := by
  rw [values_eq]
  exact OrderBall.order_formula L hc

end Direct
end
end Bethe.Net.Bond
