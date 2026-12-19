module
public import OddSpin.FanEvaluate

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Coupling the empirical law and a prescribed branch pattern -/
open OneStep
variable {N n : ℕ} [NeZero N] {u m : ℝ} {ms : List ℝ} {T : Shape} {S : Team}

lemma join_all_children (ht : Valid n T) (hs : smallSet n S) (hm : Ladder u (m::ms))
    (ih : ∀ A ⊆ S, FanModel N ms m T A)
    (W : Teams) (hw : W ⊆ parts T m S) :
    ∃ P : Law (Assignment N (m::ms)),
      (∀ f, P.avg (fanWord f (W.biUnion id)) =
        ∏ A ∈ W, (childLaw N).avg fun j =>
          test (empiricalFan ms (fun x => f (addr m j x))) T A (fun _ => sign)) ∧
      P.avg (fun v => yes (¬Matches u T (W.biUnion id) v)) ≤
        (ms.length+1:ℝ)*((W.biUnion id).card:ℝ)^2/N := by
  induction W using Finset.induction_on with
  | empty =>
    let v : Assignment N (m::ms) := fun _ => Classical.choice inferInstance
    refine ⟨Law.point v,?_,?_⟩
    · simp [fanWord]
    simp [Matches]
  | @insert A W hn hw' =>
    obtain ⟨ha,hw⟩ := Finset.insert_subset_iff.mp hw
    have hc := covers ht (Ladder.levels hm.2).le hs
    obtain ⟨P,hP,hP'⟩ := hw' hw
    obtain ⟨Q,hQ,hQ'⟩ := ih A (hc.sub _ ha)
    have hd : Disjoint A (W.biUnion id) := by
      refine Finset.disjoint_left.mpr fun i hi hi' => ?_
      obtain ⟨B,hB,hbi⟩ := Finset.mem_biUnion.mp hi'
      exact hn ((hc.eq _ ha _ (hw hB) i hi hbi).symm ▸ hB)
    rw [Finset.biUnion_insert,id]
    refine ⟨assemble A P Q,fun f => ?_,?_⟩
    · rw [Finset.prod_insert hn,assemble_word f hd,hP]
      simp_rw [hQ]
    exact (assemble_le P Q hm ht ha hd (fun _ hi _ hj =>
      cross_sep ht (Ladder.levels hm.2).le hs ha hw hn hi hj)).trans
        ((add_le_add (add_le_add_left hP' _) hQ').trans (fan_cost (hc.ne _ ha) hd _ _))

theorem sample_fan (N : ℕ) [NeZero N] (ht : Valid n T) (hs : smallSet n S)
    (hm : Ladder u ms) : FanModel N ms u T S := by
  induction ms generalizing u S with
  | nil =>
    let v : Assignment N [] := fun _ => ()
    refine ⟨Law.point v,fun f => ?_,?_⟩
    · rw [Law.point_avg]
      rfl
    simp [Matches]
  | cons m ms ih =>
    have hc := covers ht (Ladder.levels hm.2).le hs
    obtain ⟨P,hP,hP'⟩ := join_all_children (N:=N) ht hs hm
      (fun _ h => ih (hs.sub h) hm.2) _ (Finset.Subset.refl _)
    rw [hc.union] at hP hP'
    refine ⟨P,fun f => ?_,?_⟩
    · simp only [hP,empiricalFan,test,kids_node,Law.map_avg]
    simpa using hP'


end
end OddSpin.Layer
