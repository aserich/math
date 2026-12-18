module
public import Bethe.Bounds
public import Bethe.Growth

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Graph
open scoped Classical

/-- A graph with admissible weight and field data. -/
structure Model (G : Graph) where
  c : ℝ
  b : G.V → ℝ
  w : G.E → ℝ
  hc : 0 < c
  hb : 0 ≤ b
  hw : 0 ≤ w

namespace Model

variable {G : Graph} (M : Model G) {F H A : Finset G.E} {e : G.E}

/-- Free edges F, forced-open edges H. The factors of the pins are omitted.
This defines the limiting conditional even if a forced edge has weight zero. -/
def raw (H A : Finset G.E) := (∏ e ∈ A, M.w e) * G.clusters M.c M.b (A ∪ H)
def part (F H : Finset G.E) := ∑ A ∈ F.powerset, M.raw H A
def restricted (F H A : Finset G.E) := if A ⊆ F then M.raw H A else 0

theorem raw_nn (H A : Finset G.E) : 0 ≤ M.raw H A :=
  mul_nonneg (prod_nonneg fun e _ => M.hw e) (clusters_pos M.hc M.b _).le

theorem part_pos (F H : Finset G.E) : 0 < M.part F H := by
  refine sum_pos' (fun A _ => M.raw_nn _ _) ⟨∅,mem_powerset.mpr (empty_subset _),?_⟩
  rw [raw,Finset.prod_empty,one_mul]; exact clusters_pos M.hc _ _

theorem part_empty (H : Finset G.E) : M.part ∅ H = G.clusters M.c M.b H := by
  simp [part,raw]

theorem part_free (F : Finset G.E) : M.part F ∅ = G.Zsub M.c M.b M.w F := by
  simp [part,raw,Zsub,weight]

theorem part_full : M.part univ ∅ = G.Z M.c M.b M.w := by rw [part_free,Zsub_all]

theorem restricted_sum (F H : Finset G.E) : ∑ A, M.restricted F H A = M.part F H := by
  have he : univ.filter (fun A => A ⊆ F) = F.powerset := by ext; simp
  simp only [restricted,← sum_filter,he,part]

theorem restricted_nn (F H A : Finset G.E) : 0 ≤ M.restricted F H A := by
  unfold restricted; split; exact M.raw_nn _ _; exact le_rfl

def free (F H : Finset G.E) : Dist (Finset G.E) :=
  ⟨fun A => M.restricted F H A / M.part F H,
    fun A => div_nonneg (M.restricted_nn _ _ A) (M.part_pos F H).le,by
      rw [← Finset.sum_div,restricted_sum,div_self (M.part_pos _ _).ne']⟩

def law (F H : Finset G.E) := (M.free F H).image (fun A => A ∪ H)

theorem free_E (F H : Finset G.E) (f : Finset G.E → ℝ) :
    (M.free F H).E f * M.part F H = ∑ A ∈ F.powerset, M.raw H A * f A := by
  have he : univ.filter (fun A => A ⊆ F) = F.powerset := by ext; simp
  change (∑ A, M.restricted F H A / _ * f A) * _ = _
  simp only [div_mul_eq_mul_div,← Finset.sum_div,div_mul_cancel₀ _ (M.part_pos F H).ne']
  simp only [restricted,ite_mul,zero_mul,← sum_filter,he]

theorem law_E (F H : Finset G.E) (f : Finset G.E → ℝ) :
    (M.law F H).E f * M.part F H = ∑ A ∈ F.powerset, M.raw H A * f (A ∪ H) := by
  rw [law,Dist.image_E,free_E]

theorem law_free (F : Finset G.E) : M.law F ∅ = fk M.hc M.b M.hw F := by
  apply Dist.ext_E
  intro f
  apply mul_right_cancel₀ (M.part_pos F ∅).ne'
  rw [law_E,part_free,fk_E]
  simp [raw,weight]

theorem law_empty (H : Finset G.E) (f : Finset G.E → ℝ) :
    (M.law ∅ H).E f = f H := by
  apply mul_right_cancel₀ (M.part_pos ∅ H).ne'
  rw [law_E,part_empty];simp [raw,mul_comm]

theorem law_eq {f g : Finset G.E → ℝ} (he : ∀ A ⊆ F, f (A ∪ H) = g (A ∪ H)) :
    (M.law F H).E f = (M.law F H).E g := by
  apply mul_right_cancel₀ (M.part_pos F H).ne'
  rw [law_E,law_E]
  exact sum_congr rfl fun A h => congrArg _ (he A (mem_powerset.mp h))

theorem law_le {f g : Finset G.E → ℝ} (he : ∀ A ⊆ F, f (A ∪ H) ≤ g (A ∪ H)) :
    (M.law F H).E f ≤ (M.law F H).E g := by
  apply le_of_mul_le_mul_right _ (M.part_pos F H)
  rw [law_E,law_E]
  exact sum_le_sum fun A h => mul_le_mul_of_nonneg_left (he A (mem_powerset.mp h)) (M.raw_nn H A)

theorem raw_pin (H A : Finset G.E) (e : G.E) :
    M.raw (insert e H) A = M.raw H A * G.ratio M.c M.b (A ∪ H) e := by
  rw [raw,raw,union_insert,clusters_insert M.hc,mul_assoc]

theorem raw_on (H : Finset G.E) (he : e ∉ A) :
    M.raw H (insert e A) = M.w e * M.raw (insert e H) A := by
  rw [raw,raw,prod_insert he,insert_union,union_insert,mul_assoc]

theorem part_insert (H : Finset G.E) (he : e ∉ F) :
    M.part (insert e F) H = M.part F H + M.w e * M.part F (insert e H) := by
  rw [part,part,part,sum_powerset_insert he,Finset.mul_sum]
  exact congrArg _ (sum_congr rfl fun A h => M.raw_on H (fun p => he (mem_powerset.mp h p)))

def chance (F H : Finset G.E) (e : G.E) := M.w e * M.part F (insert e H) / M.part (insert e F) H

theorem closed (H : Finset G.E) (he : e ∉ F) :
    1 - M.chance F H e = M.part F H / M.part (insert e F) H := by
  unfold chance; field_simp [(M.part_pos _ _).ne']; linarith only [M.part_insert H he]

theorem chance_unit (H : Finset G.E) (he : e ∉ F) : UnitProb (M.chance F H e) := by
  refine ⟨div_nonneg (mul_nonneg (M.hw _) (M.part_pos _ _).le) (M.part_pos _ _).le,?_⟩
  rw [← sub_nonneg,closed M H he]
  exact (div_pos (M.part_pos _ _) (M.part_pos _ _)).le

theorem split_E (H : Finset G.E) (he : e ∉ F) (f : Finset G.E → ℝ) :
    (M.law (insert e F) H).E f = (1-M.chance F H e) * (M.law F H).E f +
      M.chance F H e * (M.law F (insert e H)).E f := by
  rw [M.closed H he,chance]
  apply mul_right_cancel₀ (M.part_pos (insert e F) H).ne'
  rw [law_E,sum_powerset_insert he,add_mul,mul_right_comm (M.part F H / _),mul_right_comm (M.w e * _ / _),
    div_mul_cancel₀ _ (M.part_pos _ _).ne',div_mul_cancel₀ _ (M.part_pos _ _).ne',
    mul_comm (M.part _ _),mul_assoc,mul_comm (M.part _ _),law_E,law_E,Finset.mul_sum]
  apply congrArg
  exact sum_congr rfl fun A h => by
    rw [M.raw_on H (show e ∉ A from fun p => he (mem_powerset.mp h p)),insert_union,union_insert,mul_assoc]

end Model
end
end Bethe
