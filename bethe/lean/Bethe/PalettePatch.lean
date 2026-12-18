module
public import Bethe.PaletteLaw

@[expose] public section
namespace Bethe.PaletteCount
noncomputable section
open Real Finset Filter Topology Graph
open scoped Classical
open Bethe.Tree MeasureTheory
variable {X : Type} [Fintype X] [Nonempty X]
variable {δ : ℝ} {p q : X → ℝ} {r : X × X → ℝ}

def soft (δ : ℝ) (p : X → ℝ) (i : X) := (p i+δ)/(1+Fintype.card X*δ)
def patch (δ : ℝ) (r : X × X → ℝ) (q : X → ℝ) (z : X × X) :=
  (r z + (q z.2-cols r z.2+δ)/Fintype.card X)/(1+Fintype.card X*δ)

omit [Nonempty X] in
theorem Law.soft (h : Law p) (hd : 0 < δ) : Law (soft δ p) := by
  constructor
  · intro i;have := h.nn i;unfold PaletteCount.soft; positivity
  simp only [PaletteCount.soft,← sum_div,sum_add_distrib,h.tot,sum_const,card_univ,nsmul_eq_mul]
  exact div_self (by positivity)

theorem patch_rows (h : Law r) (hq : Law q) (δ : ℝ) :
    rows (patch δ r q) = soft δ (rows r) := by
  funext i
  simp only [rows,patch,soft,← sum_div,sum_add_distrib,sum_sub_distrib,hq.tot,h.col.tot,
    sum_const,card_univ,nsmul_eq_mul,sub_self,zero_add]
  rw [mul_div_cancel_left₀ _ (by positivity)]

theorem patch_cols (r : X × X → ℝ) (q : X → ℝ) (δ : ℝ) :
    cols (patch δ r q) = soft δ q := by
  funext j
  simp only [cols,patch,soft,← sum_div,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  rw [← mul_add,mul_div_cancel_left₀ _ (by positivity)]
  ring

theorem patch_law (h : Law r) (hq : Law q) (hd : 0 < δ)
    (ha : ∀ i, |q i - cols r i| < δ) : Law (patch δ r q) := by
  constructor
  · intro z; unfold patch
    have := h.nn z
    have ht : 0 < q z.2 - cols r z.2 + δ := by linarith only [(abs_lt.mp (ha z.2)).1]
    positivity
  rw [Fintype.sum_prod_type]
  change ∑ i, rows (patch δ r q) i = 1
  rw [patch_rows h hq];exact (h.row.soft hd).tot

theorem close (hd : 0 < δ) {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc 0 (2*δ)) :
    |x - (x+y)/(1+Fintype.card X*δ)| ≤ (Fintype.card X+2:ℝ)*δ := by
  have hp : 0 < (Fintype.card X:ℝ)*δ := by positivity
  rw [sub_div' (by positivity : 1 + (Fintype.card X:ℝ)*δ ≠ 0),abs_div,
    abs_of_pos (by positivity : 0 < 1 + (Fintype.card X:ℝ)*δ)]
  refine (div_le_self (abs_nonneg _) (by linarith only [hp])).trans ?_
  rw [abs_le]
  constructor <;> nlinarith only [hx.1,hx.2,hy.1,hy.2,hp,hd]

theorem patch_close (h : Law r) (hd : 0 < δ) (ha : ∀ i, |q i - cols r i| < δ) (z : X × X) :
    |r z - patch δ r q z| ≤ (Fintype.card X+2:ℝ)*δ := by
  obtain ⟨hl,hu⟩ := abs_lt.mp (ha z.2)
  apply close (X:=X) hd (h.mem z)
  have ht : 0 < q z.2 - cols r z.2 + δ := by linarith
  exact ⟨by positivity,(div_le_self ht.le (by exact_mod_cast Fintype.card_pos (α:=X))).trans
    (by linarith)⟩
end
end Bethe.PaletteCount
