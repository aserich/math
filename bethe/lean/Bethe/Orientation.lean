module
public import Bethe.Girth

@[expose] public section
namespace Bethe.Graph
noncomputable section
open Finset Real
open scoped Classical

variable {G : Graph} {A B F : Finset G.E} {e f : G.E} {v u z : G.V}
  {S T : Finset G.V} {r s d g : ℕ}

def supp (x : G.V → ℝ) := univ.filter fun i => 0 < x i
def meetValue (x : G.V → ℝ) (e : G.E) := min (x (G.left e)) (x (G.right e))

@[simp] theorem mem_supp {i : G.V} {x : G.V → ℝ} : i ∈ supp (G:=G) x ↔ 0 < x i := by simp [supp]

theorem meet_nn {x : G.V → ℝ} (hx : 0 ≤ x) (e : G.E) : 0 ≤ meetValue (G:=G) x e :=
  le_min (hx _) (hx _)

theorem meet_pos {x : G.V → ℝ} (e : G.E) : 0 < meetValue x e ↔ e ∈ G.inner (supp x) := by
  simp [meetValue,lt_min_iff]

theorem clip_sums {X : Type} [Fintype X] {x : X → ℝ} (hx : 0 ≤ x)
    {t : ℝ} (ht : 0 ≤ t) {U : Finset X} (hu : ∀ i, i ∈ U ↔ 0 < x i)
    (hm : ∀ i ∈ U, t ≤ x i) :
    ∑ i, x i = (∑ i, max (x i - t) 0) + U.card * t := by
  rw [← nsmul_eq_mul,← sum_const]
  have he : ∑ _i ∈ U, t = ∑ i, if i ∈ U then t else 0 := by rw [← sum_filter]; simp
  rw [he,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ U
  · rw [ite_eq_left hi,max_eq_left (sub_nonneg.mpr (hm i hi)),sub_add_cancel]
  have hp := le_antisymm (le_of_not_gt (mt (hu i).mpr hi)) (hx i)
  rw [ite_eq_right hi,hp,zero_sub,max_eq_right (neg_nonpos.mpr ht),zero_add]

/-- Layer decomposition of the induced-forest inequality. -/
theorem oriented_sum (x : G.V → ℝ) (hx : 0 ≤ x) (hf : G.Forest (supp x)) (v : G.V) :
    (∑ e : G.E, meetValue x e) + x v ≤ ∑ i, x i := by
  induction hn : (supp (G:=G) x).card using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    rcases (supp (G:=G) x).eq_empty_or_nonempty with he|he
    · have hz (i : G.V) : x i = 0 :=
        le_antisymm (le_of_not_gt fun hi => by have := mem_supp.mpr hi;rw [he] at this;simp at this) (hx i)
      simp [meetValue,hz]
    obtain ⟨j,hj,hm⟩ := exists_min_image _ x he
    let t := x j
    have ht : 0 < t := mem_supp.mp hj
    let y (i : G.V) := max (x i - t) 0
    have hy : 0 ≤ y := fun _ => le_max_right _ _
    have hsub : supp (G:=G) y ⊂ supp (G:=G) x := by
      constructor
      · intro i hi
        rw [mem_supp] at hi ⊢
        unfold y at hi; rcases lt_max_iff.mp hi with h|h <;> linarith
      intro h
      have ha := mem_supp.mp (h hj)
      simp [y,t] at ha
    have hh := ih _ ((card_lt_card hsub).trans_eq hn) y hy (hf.sub hsub.1) rfl
    have ht1 : (∑ e : G.E, meetValue x e) = (∑ e : G.E, meetValue y e) +
        (G.inner (supp x)).card * t := by
      have hmin (e : G.E) (h : e ∈ G.inner (supp x)) : t ≤ meetValue x e :=
        le_min (hm _ (mem_inner.mp h).1) (hm _ (mem_inner.mp h).2)
      rw [clip_sums (meet_nn (G:=G) hx) ht.le (fun e => (meet_pos e).symm) hmin]
      congr 1
      apply sum_congr rfl
      intro e _
      unfold y meetValue
      rcases le_total (x (G.left e)) (x (G.right e)) with h|h
      · rw [min_eq_left h,min_eq_left (max_le_max (sub_le_sub h le_rfl) le_rfl)]
      rw [min_eq_right h,min_eq_right (max_le_max (sub_le_sub h le_rfl) le_rfl)]
    have ht2 : ∑ i, x i = (∑ i, y i) + (supp (G:=G) x).card * t :=
      clip_sums hx ht.le (fun _ => mem_supp) hm
    have hc : ((G.inner (supp x)).card:ℝ) + 1 ≤ (supp (G:=G) x).card := by
      exact_mod_cast (show (G.inner (supp x)).card + 1 ≤ (supp (G:=G) x).card from hf _ (Subset.refl _) he)
    have hv : x v - t ≤ y v := le_max_left _ _
    linarith only [ht1,ht2,hh,hv,mul_le_mul_of_nonneg_right hc ht.le]

theorem oriented_edge (f : G.E) (x : G.V → ℝ) (hx : 0 ≤ x) (hf : G.Forest (supp x))
    (y : G.E → ℝ) (b : ℝ) (hy : b ≤ y f)
    (hl : ∀ e, x (G.left e) ≤ y e) (hr : ∀ e, x (G.right e) ≤ y e) :
    b + (∑ i, ((G.degree i:ℝ)-1)*x i) ≤ ∑ e, y e := by
  have hh : (∑ e : G.E, meetValue x e) + max (x (G.left f)) (x (G.right f)) ≤ ∑ i, x i := by
    rw [add_max]
    exact max_le (oriented_sum _ hx hf _) (oriented_sum _ hx hf _)
  have hs : (∑ e, (x (G.left e) + x (G.right e))) + b ≤
      (∑ e, y e) + (∑ e : G.E, meetValue x e) + max (x (G.left f)) (x (G.right f)) := by
    rw [← sum_add_distrib,← sum_erase_add _ (fun e => y e + meetValue x e) (mem_univ f),
      ← sum_erase_add _ (fun e => x (G.left e) + x (G.right e)) (mem_univ f),add_assoc,add_assoc _ _ (max _ _)]
    apply add_le_add
    · apply sum_le_sum
      intro e _
      unfold meetValue
      linarith only [min_add_max (x (G.left e)) (x (G.right e)),max_le (hl e) (hr e)]
    unfold meetValue
    linarith only [hy,min_add_max (x (G.left f)) (x (G.right f))]
  simp only [sub_mul,one_mul,sum_sub_distrib,handshake]
  linarith only [hs,hh]

end
end Bethe.Graph
