module
public import Bethe.Rays

@[expose] public section
namespace Bethe.Model
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Graph
variable {G : Graph} (M : Model G) {F H A B D : Finset G.E} {e f : G.E} {i : G.V}

variable {v u : G.V} {r R l : ℕ} {η : ℝ}

variable {S : Finset G.V} {a : G.Dart} {k : ℕ}


def flagged (F : Finset G.E) (i : ℕ) := ∃ a : G.Dart, a.1 ∈ F ∧ number a = i

@[simp] theorem flagged_num : flagged F (number a) ↔ a.1 ∈ F := by
  simp [flagged,number_inj.eq_iff]

def grove (F : Finset G.E) : Bethe.Tree :=
  M.unroll.prune (fun _ i => flagged F i) (fun _ => measurableSet_setOfPred.mpr measurable_const) (by
    intro w i hi
    obtain ⟨y,_,rfl⟩ := mem_image.mp hi
    change flagged F (number y) ↔ flagged F (G.stepBack w (number y))
    rw [G.stepBack_num w y,flagged_num,flagged_num,fst_rev])

theorem grove_ports (F : Finset G.E) (v : G.V) :
    (M.grove F).ports v = (out F v).image number := by
  ext i
  change i ∈ (G.portSet v).filter (flagged F) ↔ _
  rw [mem_filter]
  constructor
  · rintro ⟨hi,h⟩
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,flagged_num.mp h⟩,rfl⟩
  rintro h
  obtain ⟨z,hz,rfl⟩ := mem_image.mp h
  exact ⟨mem_image.mpr ⟨_,(mem_filter.mp hz).1,rfl⟩,flagged_num.mpr (mem_out.mp hz).2⟩

theorem grove_half (h : G.Forest S) (hF : F ⊆ G.inner S) (g : G.V → ℝ≥0∞) (ha : a.1 ∈ F) :
    (M.grove F).half g (G.dst a) (number (G.rev a)) = ∑ x ∈ otherSide F a, g x := by
  refine h.recurse hF g (fun z => (M.grove F).half g (G.dst z) (number (G.rev z))) ?_ ha
  intro z _
  erw [Bethe.Tree.branch_eq,M.grove_ports,← image_erase number_inj,
    sum_image number_inj.injOn]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  change (M.grove F).half g (G.stepTo (G.dst z) (number y))
    (G.stepBack (G.dst z) (number y)) = _
  rw [stepTo_num,stepBack_num]

theorem grove_mass (h : G.Forest S) (hF : F ⊆ G.inner S) (g : G.V → ℝ≥0∞) (v : G.V) :
    (M.grove F).mass g v = ∑ x ∈ G.comp F v, g x := by
  erw [Bethe.Tree.mass,Bethe.Tree.star,M.grove_ports,sum_image number_inj.injOn,h.account hF]
  congr 1
  refine sum_congr rfl fun y hy => ?_
  change (M.grove F).half g (G.stepTo v (number y)) (G.stepBack v (number y)) = _
  rw [stepTo_num,stepBack_num]
  exact M.grove_half h hF g (mem_out.mp hy).2

theorem grove_size (h : G.Forest S) (hF : F ⊆ G.inner S) (v : G.V) :
    (M.grove F).size v = (G.comp F v).card := by
  erw [Bethe.Tree.size,M.grove_mass h hF];simp

theorem grove_field (h : G.Forest S) (hF : F ⊆ G.inner S) (v : G.V) :
    ((M.grove F).fieldSum v).toReal = ∑ x ∈ G.comp F v, M.b x := by
  change ((M.grove F).mass (fun v => ENNReal.ofReal (M.b v)) v).toReal = _
  erw [M.grove_mass h hF,ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
  exact sum_congr rfl fun i _ => ENNReal.toReal_ofReal (M.hb i)
theorem grove_agree (h : ∀ e ∈ G.inner (G.ball v (r+1)), e ∈ F ↔ e ∈ A) :
    (M.grove F).ports v = (M.grove A).ports v := by
  rw [M.grove_ports,M.grove_ports]
  congr 1
  ext a
  rw [mem_out,mem_out]
  apply and_congr_right
  intro hs;subst v
  apply h
  exact (G.dart_link a).inner (in_ball _ _)
    (mem_ball.mpr ((Near.one (show G.adj _ _ from ⟨_,G.dart_link a⟩)).mono (by omega)))

theorem grove_branch (g : G.V → ℝ≥0∞) (i : ℕ)
    (h : ∀ e ∈ G.inner (G.ball v r), e ∈ F ↔ e ∈ A) :
    (M.grove F).branch g (r+1) v i = (M.grove A).branch g (r+1) v i := by
  induction r generalizing v i with
  | zero =>
    erw [Bethe.Tree.branch,Bethe.Tree.branch]
    simp only [Bethe.Tree.flip,Bethe.Tree.branch,sum_const_zero]
  | succ r ih =>
    erw [Bethe.Tree.branch,Bethe.Tree.branch]
    dsimp only
    erw [M.grove_agree h]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have hj' := (mem_erase.mp hj).2
    rw [M.grove_ports] at hj'
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hj'
    have h₀ := (mem_out.mp ha).1
    subst v
    change (M.grove F).branch g (r+1) (G.stepTo (G.src a) (number a)) (G.stepBack (G.src a) (number a)) =
      (M.grove A).branch g (r+1) (G.stepTo (G.src a) (number a)) (G.stepBack (G.src a) (number a))
    rw [stepTo_num]
    have hn : G.close (G.src a) 1 (G.dst a) := Near.one ⟨_,G.dart_link a⟩
    exact ih _ (fun e he => h e (inner_mono (ball_sub hn (by omega)) he))

theorem grove_ball (g : G.V → ℝ≥0∞)
    (h : ∀ e ∈ G.inner (G.ball v r), e ∈ F ↔ e ∈ A) :
    (M.grove F).ballMass g r v = (M.grove A).ballMass g r v := by
  let i := M.unroll.spare v
  have hn (B : Finset G.E) : i ∉ (M.grove B).ports v :=
    fun hi => M.unroll.spare_out v (mem_filter.mp hi).1
  have hh := M.grove_branch g i h
  erw [Bethe.Tree.branch,Bethe.Tree.branch] at hh
  dsimp only at hh
  erw [erase_eq_of_notMem (hn F),erase_eq_of_notMem (hn A)] at hh
  exact hh

end
end Bethe.Model
