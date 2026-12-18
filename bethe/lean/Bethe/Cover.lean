module
public import Bethe.Sort
public import Bethe.Lower

@[expose] public section
namespace Bethe.Graph
noncomputable section
open Finset Real Channel
open scoped Classical

variable (G : Graph)

abbrev Sheets (m : ℕ) := G.E → Equiv.Perm (Fin m)

variable {m : ℕ} [NeZero m]

/-- Number the sheets in each vertex fibre, and index a lifted edge by
the sheet at its first port. The permutation records its second port. -/
abbrev lift (σ : G.Sheets m) : Graph where
  V := G.V × Fin m
  E := G.E × Fin m
  left z := (G.left z.1,z.2)
  right z := (G.right z.1,σ z.1 z.2)

variable {G} {b : G.V → ℝ} {w : G.E → ℝ} {c : ℝ} (σ : G.Sheets m)

def fibre (p : (G.lift σ).V → ℝ) (v : G.V) (i : Fin m) := p (v,i)
def ranked (p : (G.lift σ).V → ℝ) (i : Fin m) (v : G.V) :=
  p (v,Tuple.sort (fibre σ p v) i)

theorem lift_n : (G.lift σ).n = G.n * m := by
  change (Fintype.card (G.V × Fin m):ℝ) = _
  simp [n]

theorem lift_degree (v : G.V) (i : Fin m) :
    (G.lift σ).degree (v,i) = G.degree v := by
  change (∑ z : G.E × Fin m, (G.lift σ).inc (v,i) z) = _
  rw [degree,Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ => ?_
  simp only [inc,lift,Prod.mk.injEq,← Equiv.eq_symm_apply,sum_add_distrib]
  by_cases hl : G.left e = v <;> by_cases hr : G.right e = v <;> simp [hl,hr]

theorem lift_bounded {d : ℕ} (h : G.bounded d) : (G.lift σ).bounded d := by
  rintro ⟨v,i⟩
  rw [lift_degree]
  exact h v

theorem lift_value (b : G.V → ℝ) (w : G.E → ℝ) (p : G.V → ℝ) (c : ℝ) :
    (G.lift σ).value c (b ∘ Prod.fst) (w ∘ Prod.fst) (p ∘ Prod.fst) = G.value c b w p := by
  rw [value,lift_n,value,bulk,bulk]
  simp only [lift,Fintype.sum_prod_type,Function.comp_apply,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum]
  have hn : (m:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  rw [← mul_add,mul_comm G.n,mul_div_mul_left _ _ hn]

theorem lift_value_sorted (hc : 0 < c) (hw : 0 ≤ w) (b : G.V → ℝ)
    {p : (G.lift σ).V → ℝ} (hp : Trial (G:=G.lift σ) c p) :
    (G.lift σ).value c (b ∘ Prod.fst) (w ∘ Prod.fst) p ≤
    (∑ i, G.value c b w (ranked σ p i)) / m := by
  unfold value
  rw [← Finset.sum_div,div_div, lift_n]
  apply div_le_div_of_nonneg_right _ (by have := G.n_pos; positivity)
  rw [sum_add_distrib]
  apply add_le_add
  · unfold bulk
    rw [Fintype.sum_prod_type,sum_comm (s:=univ (α:=Fin m))]
    exact le_of_eq (sum_congr rfl fun v _ =>
      (Equiv.sum_comp (Tuple.sort (fibre σ p v)) (fun i => site c (b v) (p (v,i)))).symm)
  rw [Fintype.sum_prod_type,sum_comm (s:=univ (α:=Fin m))]
  apply sum_le_sum
  intro e _
  exact K_sorted hc (hw e) (x:=fibre σ p (G.left e)) (y:=fibre σ p (G.right e))
    (fun _ => (hp _).unit hc) (fun _ => (hp _).unit hc) (σ e)

theorem lift_B (hc : 0 < c) (hb : 0 ≤ b) (hw : 0 ≤ w) :
    (G.lift σ).Bval c (b ∘ Prod.fst) (w ∘ Prod.fst) = G.Bval c b w := by
  apply le_antisymm
  · apply B_le hc
    intro p hp
    refine (lift_value_sorted σ hc hw b hp).trans ?_
    rw [div_le_iff₀ (by exact_mod_cast (NeZero.pos m) : (0:ℝ) < m)]
    have ht (i : Fin m) : G.value c b w (ranked σ p i) ≤ G.Bval c b w :=
      le_B hc hb hw fun v => hp _
    simpa [mul_comm] using sum_le_sum (s:=univ) (fun i _ => ht i)
  apply B_le hc
  intro p hp
  rw [← lift_value σ]
  exact le_B hc (fun i => hb i.1) (fun e => hw e.1) (fun i => hp i.1)

def coverP (c : ℝ) (b : G.V → ℝ) (w : G.E → ℝ) (σ : G.Sheets m) :=
  (G.lift σ).P c (b ∘ Prod.fst) (w ∘ Prod.fst)

theorem cover_lower (hc : 0 < c) (hb : 0 ≤ b) (hw : 0 ≤ w) :
    G.Bval c b w ≤ coverP c b w σ := by
  rw [← lift_B σ hc hb hw]
  exact lower hc (fun i => hb i.1) (fun e => hw e.1)

end
end Bethe.Graph
