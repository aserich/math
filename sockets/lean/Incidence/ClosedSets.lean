import Incidence.Components
open Real Finset Topology
open scoped Classical symmDiff
noncomputable section
namespace Codes.Pools
variable {n : ℕ}


abbrev Lift (n : ℕ) := Fin 3 → Equiv.Perm (Fin n)

def lifted (f : Lift n) : Wiring n where
  toFun i := (f i.2 i.1, i.2)
  invFun i := ((f i.2).symm i.1, i.2)
  left_inv i := by simp
  right_inv i := by simp

variable {X : Type} [Fintype X] [DecidableEq X]

def mark (s t : Finset X) (e : Equiv.Perm X) : ℝ :=
  if s.map e.toEmbedding = t then 1 else 0

/-- A fixed subset has a uniform image among subsets of its size. -/
theorem image_probability {s t : Finset X} (h : s.card = t.card) :
    (Selection.Dist.uniform (Equiv.Perm X)).E (mark s t) =
       ((Fintype.card X).choose s.card : ℝ)⁻¹ := by
  let B := powersetCard s.card (univ : Finset X)
  let p := Selection.Dist.uniform (Equiv.Perm X)
  have size : B.card = (Fintype.card X).choose s.card := by simp [B]
  have hc : 0 < (B.card:ℝ) := by
    exact_mod_cast card_pos.mpr (show B.Nonempty from
      ⟨s,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩)
  have eq (a : Finset X) (ha : a ∈ B) :
      p.E (mark s a) = p.E (mark s t) := by
    obtain ⟨l,hl⟩ := Equiv.Perm.exists_map_finset_eq a t ((mem_powersetCard.mp ha).2.trans h)
    unfold p
    rw [Selection.Dist.uniform_E,Selection.Dist.uniform_E]
    congr 1
    apply Fintype.sum_equiv (Equiv.mulLeft l)
    intro e
    have he : s.map (l * e).toEmbedding = (s.map e.toEmbedding).map l.toEmbedding := by
      rw [map_map];rfl
    change mark s a e = mark s t (l * e)
    simp only [mark,he,← hl,map_inj]
  have total (e : Equiv.Perm X) : (∑ a ∈ B, mark s a e) = 1 := by
    have mem : s.map e.toEmbedding ∈ B :=
      mem_powersetCard.mpr ⟨subset_univ _,card_map _⟩
    simp [mark,mem]
  have hs : (B.card:ℝ) * p.E (mark s t) = 1 := by
    rw [← nsmul_eq_mul,← sum_const]
    refine Eq.trans (sum_congr rfl fun a ha => (eq a ha).symm) ?_
    rw [← Selection.Dist.sum p B (fun e a => mark s a e),funext total,p.const]
  rw [← size,← one_div,eq_div_iff hc.ne',mul_comm]
  exact hs

theorem single_probability (s t : Finset (Fin n)) (h : s.card = t.card) :
    (Selection.Dist.uniform (Wiring n)).E (hit (ports s) (ports t)) =
      ((3*n).choose (3*s.card):ℝ)⁻¹ := by
  have hw : (ports s).card = (ports t).card := by simp [ports,h]
  have hh := image_probability hw
  change (Selection.Dist.uniform (Wiring n)).E (mark (ports s) (ports t)) = _
  rw [hh]
  simp [ports,mul_comm]

theorem lifted_edge (s t : Finset (Fin n)) (e : Lift n) :
    hit (ports s) (ports t) (lifted e) = ∏ r, mark s t (e r) := by
  have eq : (ports s).map (lifted e).toEmbedding = ports t ↔
      ∀ r, s.map (e r).toEmbedding = t := by
    simp only [Finset.ext_iff,Prod.forall,mem_map,ports,mem_product,mem_univ,and_true,
      Equiv.toEmbedding_apply,lifted,Equiv.coe_fn_mk,Prod.mk.injEq]
    -- Only the permutation with the given check index can supply an edge.
    rw [forall_comm]
    refine forall_congr' fun r => forall_congr' fun i => ?_
    simp
  by_cases h : ∀ r, s.map (e r).toEmbedding = t
  · simp [hit,mark,eq,h]
  · have hh := h
    push Not at hh
    obtain ⟨r,hr⟩ := hh
    have hz : mark s t (e r) = 0 := ite_eq_right hr
    rw [prod_eq_zero (mem_univ r) hz]
    exact ite_eq_right (mt eq.mp h)

theorem lift_probability (s t : Finset (Fin n)) (h : s.card = t.card) :
    (Selection.Dist.uniform (Lift n)).E (fun e => hit (ports s) (ports t) (lifted e)) =
      ((n.choose s.card:ℝ)⁻¹)^3 := by
  have hp := image_probability h
  rw [Fintype.card_fin] at hp
  simp_rw [lifted_edge,← hp]
  rw [Selection.Dist.uniform_E,Selection.Dist.uniform_E,← Fintype.prod_sum
    (fun _ : Fin 3 => mark s t)]
  simp [Lift,div_pow]
end Codes.Pools
