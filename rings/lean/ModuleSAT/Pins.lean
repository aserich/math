module
public import ModuleSAT.Size

@[expose] public section
namespace ModuleSAT
open Real Finset Fintype
noncomputable section

variable {A F W : Type*} [AddCommGroup A] [AddCommGroup F] [AddCommGroup W]

/-- Exact joint support, with no assumption that f and g test disjoint inputs. -/
def FullPair (L : AddSubgroup A) (f : A →+ F) (g : A →+ W) : Prop :=
  ∀ y ∈ L.map f, ∀ z ∈ L.map g, ∃ x ∈ L, f x = y ∧ g x = z

theorem full_pair_iff (L : AddSubgroup A) (f : A →+ F) (g : A →+ W) :
    FullPair L f g ↔ L.map f ≤ (L ⊓ g.ker).map f := by
  constructor
  · intro h y hy
    obtain ⟨x,hx,he,hz⟩ := h y hy 0 (L.map g).zero_mem
    exact AddSubgroup.mem_map.mpr ⟨x, ⟨hx, AddMonoidHom.mem_ker.mpr hz⟩,he⟩
  intro h y hy z hz
  obtain ⟨w,hw,rfl⟩ := AddSubgroup.mem_map.mp hz
  have hdiff := h ((L.map f).sub_mem hy (AddSubgroup.mem_map.mpr ⟨w,hw,rfl⟩))
  obtain ⟨u,⟨hu,hk⟩,hf⟩ := AddSubgroup.mem_map.mp hdiff
  exact ⟨u+w, L.add_mem hu hw, by rw [map_add,hf,sub_add_cancel],
    by rw [map_add, AddMonoidHom.mem_ker.mp hk, zero_add]⟩

theorem full_pair_stable {L : AddSubgroup A} {f : A →+ F} {g : A →+ W}
    (h : FullPair L f g) (C : AddSubgroup W) : (L ⊓ C.comap g).map f = L.map f :=
  le_antisymm (AddSubgroup.map_mono inf_le_left)
    (((full_pair_iff L f g).mp h).trans
      (AddSubgroup.map_mono (inf_le_inf le_rfl (g.ker_le_comap C))))

variable [Finite F]

theorem pin_gap {L : AddSubgroup A} {f : A →+ F} {g : A →+ W}
    (h : ¬ FullPair L f g) :
    log 2 ≤ hsize (L.map f) - hsize ((L ⊓ g.ker).map f) := by
  have hnot := mt (full_pair_iff L f g).mpr h
  have hle : (L ⊓ g.ker).map f ≤ L.map f := AddSubgroup.map_mono inf_le_left
  simpa only [cost, inf_eq_right.mpr hle] using cost_ge hnot

/-- Pathwise bound on all exceptional steps, hence valid under averaging
    over any design or random pin order. -/
theorem pin_budget (T : ℕ) (f : A →+ F) (g : ℕ → A →+ W) (L : ℕ → AddSubgroup A)
    (hstep : ∀ t, L (t+1) = L t ⊓ (g t).ker)
    (bad : Finset ℕ) (hs : bad ⊆ range T)
    (hn : ∀ t ∈ bad, ¬ FullPair (L t) f (g t)) :
    bad.card * log 2 ≤ log (Nat.card F) := by
  let e (t : ℕ) := hsize ((L t).map f)
  have hsucc (t : ℕ) : e (t+1) ≤ e t := by
    unfold e
    rw [hstep]
    exact hsize_mono (AddSubgroup.map_mono inf_le_left)
  calc
    _ = ∑ _t ∈ bad, log 2 := by simp
    _ ≤ ∑ t ∈ bad, (e t - e (t+1)) := by
      apply sum_le_sum
      intro t ht
      unfold e
      rw [hstep]
      exact pin_gap (hn t ht)
    _ ≤ ∑ t ∈ range T, (e t - e (t+1)) :=
      sum_le_sum_of_subset_of_nonneg hs fun t _ _ => sub_nonneg.mpr (hsucc t)
    _ = e 0 - e T := sum_range_sub' e T
    _ ≤ e 0 := sub_le_self _ (hsize_nonneg _)
    _ ≤ hsize (⊤ : AddSubgroup F) := hsize_mono le_top
    _ = _ := by rw [hsize, AddSubgroup.card_top]

end
end ModuleSAT

