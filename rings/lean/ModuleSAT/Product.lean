module
public import ModuleSAT.Loss
public import ModuleSAT.Stops

@[expose] public section
namespace ModuleSAT
open Real Finset Fintype
noncomputable section

variable {E F V : Type*} [AddCommGroup F]

def box (E : Type*) (H : AddSubgroup F) : AddSubgroup (E → F) :=
  AddSubgroup.pi Set.univ fun _ => H

@[simp] theorem mem_box {H : AddSubgroup F} {x : E → F} :
    x ∈ box E H ↔ ∀ i, x i ∈ H := by
  simp [box, AddSubgroup.mem_pi]

def boxEquiv (E : Type*) (H : AddSubgroup F) : box E H ≃ (E → H) where
  toFun x e := ⟨x.val e, mem_box.mp x.property e⟩
  invFun y := ⟨fun e => y e, mem_box.mpr fun e => (y e).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem hsize_box [Finite E] (H : AddSubgroup F) : hsize (box E H) =
    Nat.card E * hsize H := by
  unfold hsize
  rw [Nat.card_congr (boxEquiv E H), Nat.card_fun, Nat.cast_pow, log_pow]

def restrict (S : Finset E) : (E → F) →+ (S → F) where
  toFun x i := x i
  map_zero' := rfl
  map_add' _ _ := rfl

variable [DecidableEq E] [Fintype E]
theorem no_missing_support (I : AddSubgroup (E → F)) (H : AddSubgroup F) :
    box E H ⊓ (restrict (misses I H)).ker ≤ I := by
  rintro y ⟨hy,hzero⟩
  rw [← single_sum y]
  apply I.sum_mem
  intro e _
  by_cases hg : Good I H e
  · exact hg _ (mem_box.mp hy e)
  have hz : y e = 0 := congrFun (AddMonoidHom.mem_ker.mp hzero) ⟨e,mem_misses.mpr hg⟩
  simp [hz]

variable [Finite F]

theorem cost_misses (I : AddSubgroup (E → F)) (H : AddSubgroup F) :
    cost (box E H) I ≤ (misses I H).card * hsize H := by
  let S := misses I H
  have hit : (box E H).map (restrict S) ≤ box ↥S H := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := AddSubgroup.mem_map.mp hy
    exact mem_box.mpr fun i => mem_box.mp hx ↑i
  calc
    _ ≤ cost (box E H) (restrict S).ker :=
      sub_le_sub le_rfl (hsize_mono (le_inf inf_le_left (no_missing_support I H)))
    _ = hsize ((box E H).map (restrict S)) := (image_cost _ _).symm
    _ ≤ hsize (box ↥S H) := hsize_mono hit
    _ = _ := by rw [hsize_box, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Rank deficiency is bounded by the number of missing rows, also with
    pins on the image on the right side of the inequality. -/
theorem bound_deficit {G : Type*} [AddCommGroup G] [Finite G]
    (B : G →+ (E → F)) (H : AddSubgroup F)
    {I : AddSubgroup (E → F)} (hI : I ≤ B.range) :
    loss B.ker ((box E H).comap B) (Nat.card E * hsize H) ≤
      (misses I H).card * hsize H := by
  rw [← hsize_box, loss_eq_index, index_cost]
  exact (cost_misses B.range H).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (misses_mono hI))
      (hsize_nonneg H))

omit [Finite F] in
theorem product_release {D G : Type*} [Fintype D] [AddCommGroup G]
    (v : E → D → V) (a : E → D → G →+ F)
    {K : AddSubgroup G} {J : AddSubgroup F} (ha : Onto a K J)
    {r : ℕ} (hs : FewStops v r) {I : AddSubgroup (E → F)}
    (hI : I ≤ (system v a).range) (hf : (misses I J).card < r)
    (z : G) (b : E → F) (hb : ∀ e, b e - ∑ j, a e j z ∈ J) :
    ∃ u, system v a u = b := by
  have hc := release_pins v a ha hs hI hf
  exact shifted _ (covers_good hc) (fun _ => z) b hb

end
end ModuleSAT

