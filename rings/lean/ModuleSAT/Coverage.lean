module
public import ModuleSAT.Reject

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {M N D R : ℕ → ℕ} {u' v' : ℕ → ℝ}
  {f g : Law G → ℝ}
  {H J : AddSubgroup F}
  {p : Dist (G →+ F)} {K : AddSubgroup G} {α β : G →+ F}

def lacking (H : AddSubgroup F) (Z : Batch G F k n m) :=
  ¬box (Fin m) H ≤ (mat Z).range

theorem interior_release (p : Dist (G →+ F)) (hk : 3 ≤ k) (h : Density M t)
    (ht : 0 < t) (hs : t < s) (hz : pressure (iid p k) H s = 0) :
    Vanishes (fun n => chance (draws (iid p k) (n+1) (M n)) (lacking H)) := by
  let w := iid p k
  let b := stopRadius k (t+1)
  have he := ((deletion_union w h span_thin (radius_pos hk (t+1))).add
      (negligible_zero (fun _ hd => available p hk h ht span_thin hs hz hd))).add
      (negligible_zero (fun _ _ => stop_limit w hk h (lt_add_one t)))
  apply he.vanish (fun _ => chance_nn _ _)
  intro δ _
  refine Eventually.of_forall fun n => ?_
  rw [← paired_prob _ (spanAt n) (lacking H),← paired_prob _ (spanAt n)]
  refine le_trans ?_ (add_le_add (chance_pair _ _ _) le_rfl)
  refine le_trans (chance_delta _ ?_) (chance_pair _ _ _)
  intro z hz' hbad
  rw [paired,Dist.prod_apply] at hz'
  have hz₁ := pos_of_mul_pos_left hz' (Dist.nn _ _)
  by_cases hg : sparseGraph b z.1
  · left
    by_cases hμ : unavailable p k H δ (survey z)
    · exact .inr hμ
    unfold unavailable at hμ
    push Not at hμ
    obtain ⟨J,hJ,hH,hm⟩ := hμ
    exact .inl ⟨J,hm.le,Classical.byContradiction fun hn => hbad (reach_all hz₁ hJ hH hg hn)⟩
  exact .inr hg

omit [Finite G] [Finite F] in
theorem lacking_cons {Z : Batch G F k n m} (h : lacking H Z) (r : Row G F k n) :
    lacking H (Fin.cons r Z) := by
  intro he
  apply h
  intro y hy
  have hh : Fin.cons (0:F) y ∈ box (Fin (m+1)) H := by
    rw [mem_box,Fin.forall_fin_succ]
    simp [mem_box.mp hy]
  obtain ⟨x,hx⟩ := AddMonoidHom.mem_range.mp (he hh)
  exact AddMonoidHom.mem_range.mpr ⟨x,funext fun i => by
    simpa only [mat_apply,Fin.cons_succ] using congrFun hx i.succ⟩

theorem lacking_mono (w : Marks G F k) (H : AddSubgroup F) (n : ℕ) [NeZero n] :
    Monotone fun m => chance (draws w n m) (lacking H) := by
  apply monotone_nat_of_le_succ
  intro m
  rw [chance,draws,draws,chance,iid_succ]
  exact (Dist.const _ _).symm.trans_le (Dist.mono _ fun r =>
    Dist.mono _ fun Z => mask_mono (fun h => lacking_cons h r))

/-- If the limiting deficit still vanishes at a strictly larger density,
    the entire product group lies in the image with high probability. -/
theorem full_coverage (p : Dist (G →+ F)) (hk : 3 ≤ k) (h : Density M t)
    (hs : t < s) (hz : pressure (iid p k) H s = 0) :
    Vanishes (fun n => chance (draws (iid p k) (n+1) (M n)) (lacking H)) := by
  obtain ⟨u,ht,hu⟩ := exists_between hs
  have hp := h.nonneg.trans_lt ht
  apply (interior_release p hk (count_density hp.le) hp hu hz).bound
  filter_upwards [h.before (count_density hp.le) ht] with n hn
  rw [abs_of_nonneg (chance_nn _ _)]
  exact lacking_mono _ _ _ hn.le

theorem distinct_coverage (p : Dist (G →+ F)) (hk : 3 ≤ k) (h : Density M t)
    (hs : t < s) (hz : pressure (iid p k) H s = 0) :
    Vanishes (fun n => chance (experiment (iid p k) (n+1) (M n)) (lacking H)) :=
  gate_zero _ h (φ := fun _ Z => mask (lacking H Z)) (fun _ _ => mask_nn _)
    (full_coverage p hk h hs hz)

end
end ModuleSAT

