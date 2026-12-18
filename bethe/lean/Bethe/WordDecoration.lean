module
public import Bethe.WordMeasure

@[expose] public section
namespace Bethe.Tree.Numbering
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {T : Tree} {v : T.V} {l t s : List ℕ} {i j k : ℕ}

namespace Data
variable (A : Data T c W)


theorem vertex (v : T.V) : Net.Law.sites (A.root v) = T.vertex c A.x v := by
  simp [Net.Law.sites,root,Tree.vertex,arrival]

theorem edges (v : T.V) : Net.Law.bonds (A.root v) = T.star (T.edge c A.x) v := by
  unfold Net.Law.bonds root
  rw [A.center,sum_image idx_inj.injOn]
  refine sum_congr rfl fun i _ => ?_
  have hw : (A.net v).w (idx []) (idx [i]) = T.w v i := by
    simpa [step,itinerary,avoids,arrival] using A.w_idx v [] i
  simp [hw,arrival,Tree.edge]

theorem objective (hc : 0 < c) : A.law.objective = T.extended c A.x := by
  unfold Net.Law.objective extended extendedPair edgeLoss
  have hm : Measurable (fun v : Net.Root c W => ENNReal.ofReal (-(Net.Law.bonds v / 2))) :=
    ((Net.Law.mbonds hc).div_const 2).neg.ennreal_ofReal
  rw [A.measure,integral_map A.mroot.aemeasurable Net.Law.msites.aestronglyMeasurable,
    lintegral_map hm A.mroot]
  simp only [A.vertex,A.edges]

theorem reaches (h : (A.net v).Reach (idx []) j) : j ∈ here T v := by
  cases h with
  | refl => exact here_idx.mpr trivial
  | tail _ hj => exact closed (T:=T) (v:=v) hj

theorem visited (hl : T.visits v l) : (A.net v).Reach (idx []) (idx l) := by
  induction l using List.reverseRecOn with
  | nil => exact .refl
  | append_singleton l i ih =>
    obtain ⟨hv,hi,_⟩ := (T.visit_last _ _ _).mp hl
    apply Relation.ReflTransGen.tail (ih hv)
    rw [A.near_idx]
    exact (forward hl) ▸ mem hv hi

def one_copy (v : T.V) : T.Vertex v ≃ {j // (A.net v).Reach (idx []) j} :=
  Equiv.ofBijective (fun p => ⟨idx p.val,A.visited p.property⟩)
    ⟨fun _ _ h => Subtype.ext (idx.injective (congrArg Subtype.val h)),by
      rintro ⟨j,hj⟩
      exact ⟨⟨idx.symm j,A.reaches hj⟩,Subtype.ext (idx.apply_symm_apply j)⟩⟩

theorem incoming (hl : T.visits v l) (hi : i ∈ T.ports (T.arrival v l)) :
    (A.net v).receive (idx l) (idx (step T v l i)) = T.receive c A.u (T.arrival v l) i := by
  obtain ⟨_,he,hb⟩ := step_laws hl hi
  have hh := A.u_idx v (step T v l i) (T.back (T.arrival v l) i)
  rw [hb,he] at hh
  rw [Net.receive,A.w_idx,hh]
  rfl

theorem field (hl : T.visits v l) :
    (A.net v).total (idx l) = T.total c T.b A.u (T.arrival v l) := by
  rw [Net.total,A.b_idx,A.near_idx,visible hl,
    sum_image (idx.injective.comp (port_inj T v l)).injOn]
  exact congrArg (_+·) (sum_congr rfl fun i hi => A.incoming hl hi)

theorem cavity (h : T.BP c A.x A.u) : A.law.BP := by
  refine (ae_map_iff A.mroot.aemeasurable Net.msolution).mpr ?_
  filter_upwards [T.ae_arrival (h.root.and (h.nonneg.and h.solved.balance))] with v hv
  intro j hj
  obtain ⟨l,rfl⟩ := idx.surjective j
  have hl := here_idx.mp (A.reaches (v:=v) hj)
  obtain ⟨hx,hn,hu⟩ := hv l hl
  change (A.net v).obey (idx l)
  rw [Net.obey_iff,A.x_idx,A.field hl,A.near_idx]
  refine ⟨hx,fun k hk => ?_⟩
  obtain ⟨_,i,hi,rfl⟩ := see hk
  rw [A.u_idx,A.incoming hl hi]
  exact ⟨hn _ hi,hu _ hi⟩

end Data
end
end Bethe.Tree.Numbering
