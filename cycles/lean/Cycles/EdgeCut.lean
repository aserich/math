module
public import Cycles.Locality
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

@[expose] public section
namespace Cycles.Graph
noncomputable section
open Finset Real
open scoped Classical

variable (G : Graph)

abbrev retain (F : Finset G.E) : Graph where
  V := G.V
  E := ↥F
  left e := G.left e.val
  right e := G.right e.val
  loopless _ := G.loopless _
  simple _ _ h := Subtype.ext (G.simple _ _ h)

variable (F : Finset G.E)

theorem retain_conn (A : Finset ↥F) :
    (G.retain F).conn A = G.conn (A.image Subtype.val) := by
  have he (v u : G.V) : (∃ e ∈ A, G.left e.val = v ∧ G.right e.val = u) ↔
      (∃ e ∈ A.image Subtype.val, G.left e = v ∧ G.right e = u) := by
    constructor
    · rintro ⟨e,he,hh⟩; exact ⟨_,mem_image_of_mem _ he,hh⟩
    rintro ⟨f,hf,hh⟩
    obtain ⟨e,h,rfl⟩ := mem_image.mp hf
    exact ⟨e,h,hh⟩
  exact congrArg Relation.EqvGen (funext fun v => funext fun u => propext (he v u))

theorem retain_k (A : Finset ↥F) :
    (G.retain F).k A = G.k (A.image Subtype.val) := by
  unfold k comps comp
  rw [retain_conn]

def restrictedZ (q w : ℝ) := ∑ A ∈ F.powerset, q ^ G.k A * w ^ A.card

theorem retain_Z (q w : ℝ) : (G.retain F).Z q w = G.restrictedZ F q w := by
  refine sum_bij (fun A _ => A.image (fun x : ↥F => x.val)) ?_ ?_ ?_ ?_
  · intro A _
    apply mem_powerset.mpr
    exact image_subset_iff.mpr (fun e _ => e.property)
  · exact fun _ _ _ _ h => image_injective Subtype.val_injective h
  · intro B hB
    refine ⟨B.subtype (· ∈ F),mem_univ _,?_⟩
    ext x
    constructor
    · intro h
      obtain ⟨e,he,rfl⟩ := mem_image.mp h
      exact mem_subtype.mp he
    exact fun hx => mem_image.mpr ⟨⟨x,mem_powerset.mp hB hx⟩,mem_subtype.mpr hx,rfl⟩
  · intro A _
    rw [retain_k,card_image_of_injective _ Subtype.val_injective]

theorem restricted_full (q w : ℝ) : G.restrictedZ univ q w = G.Z q w := by
  unfold restrictedZ Z; rw [powerset_univ]

variable {q w : ℝ}

theorem restricted_pos (hq : 1 ≤ q) (hw : 0 ≤ w) : 0 < G.restrictedZ F q w := by
  have hq' : 0 < q := lt_of_lt_of_le zero_lt_one hq
  apply sum_pos' (fun _ _ => by positivity)
  exact ⟨∅,mem_powerset.mpr (empty_subset _),by simp; positivity⟩

theorem edge_increment (hq : 1 ≤ q) (hw : 0 ≤ w) {e : G.E} (he : e ∉ F) :
    G.restrictedZ F q w ≤ G.restrictedZ (insert e F) q w ∧
    G.restrictedZ (insert e F) q w ≤ (1+w)*G.restrictedZ F q w := by
  have hq' : 0 < q := lt_of_lt_of_le zero_lt_one hq
  unfold restrictedZ
  rw [sum_powerset_insert he,add_mul,one_mul,Finset.mul_sum]
  refine ⟨le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity),
    add_le_add le_rfl (sum_le_sum ?_)⟩
  intro A hA
  have hk : G.k (insert e A) ≤ G.k A := by
    have hl : (G.k (insert e A) : ℝ) - G.k A ≤ 0 := by rw [k_insert]; split <;> norm_num
    exact_mod_cast sub_nonpos.mp hl
  rw [card_insert_of_notMem (fun h => he (mem_powerset.mp hA h)),pow_succ]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq hk) (by positivity)).trans_eq (by ring)

theorem log_loss (hq : 1 ≤ q) (hw : 0 ≤ w) (T : Finset G.E) (ht : Disjoint T F) :
    log (G.restrictedZ (T ∪ F) q w) - log (G.restrictedZ F q w) ∈
    Set.Icc (0:ℝ) ((T.card:ℝ)*log (1+w)) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert e T he ih =>
    have hh := disjoint_insert_left.mp ht
    have hp := G.restricted_pos (T ∪ F) hq hw
    have hi := G.edge_increment (T ∪ F) hq hw (notMem_union.mpr ⟨he,hh.1⟩)
    have hu := log_le_log (hp.trans_le hi.1) hi.2
    rw [log_mul (by positivity) hp.ne'] at hu
    rw [insert_union,card_insert_of_notMem he,Nat.cast_succ]
    obtain ⟨ha,hb⟩ := ih hh.2
    constructor <;> linarith only [ha,hb,log_le_log hp hi.1,hu]

theorem retain_estimate (hq : 1 ≤ q) (hw : 0 ≤ w) :
    |G.P q w - (G.retain F).P q w| ≤
      ((univ \ F).card:ℝ) / G.n * log (1+w) := by
  have h := G.log_loss F hq hw (univ \ F) (disjoint_left.mpr fun _ h t => (mem_sdiff.mp h).2 t)
  rw [sdiff_union_of_subset (subset_univ _),restricted_full] at h
  unfold P
  rw [retain_Z,show (G.retain F).n = G.n from rfl,← sub_div,abs_div,abs_of_pos G.n_pos,
    abs_of_nonneg h.1,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h.2 G.n_pos.le

end
end Cycles.Graph
