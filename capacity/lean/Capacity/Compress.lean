module

public import Capacity.Round
public import Capacity.Projection

/-! A deterministic quantizer with a finite alphabet independent of
the original output alphabet. Its recovery kernel is used for analysis. -/
@[expose] public section
namespace Capacity
open Finset
noncomputable section

namespace Ch
variable {A : Type} [Fintype A] [Nonempty A] (Q : Ch A)

abbrev Cell (A : Type) [Fintype A] (h : ℕ) := A → Fin (h*Fintype.card A+1)
def marginal : FD Q.Y := (FD.unif A).bind Q.law

theorem marginal_bound (a : A) (y : Q.Y) :
    Q.law a y ≤ Fintype.card A * Q.marginal y := by
  rw [marginal,FD.bind_apply,FD.unif_E,mul_div_cancel₀ _ (by positivity)]
  exact single_le_sum (f:=fun a ↦ Q.law a y) (fun _ _ ↦ FD.nn _ _) (mem_univ a)

theorem index_le (h : ℕ) (y : Q.Y) (a : A) :
    ⌊(h:ℝ)*Q.law a y/Q.marginal y⌋₊ ≤ h*Fintype.card A := by
  rcases (Q.marginal.nn y).eq_or_lt with he|hy
  · simp [← he]
  have ht := mul_le_mul_of_nonneg_left (Q.marginal_bound a y) (Nat.cast_nonneg (α:=ℝ) h)
  rw [← mul_assoc,← Nat.cast_mul] at ht
  exact (Nat.floor_mono ((div_le_iff₀ hy).mpr ht)).trans_eq (Nat.floor_natCast _)

def quant (h : ℕ) (y : Q.Y) : Cell A h :=
  fun a ↦ ⟨_,Nat.lt_succ_iff.mpr (Q.index_le h y a)⟩

theorem quant_range (h : ℕ) (y : Q.Y) (a : A) :
    (((Q.quant h y a).val:ℝ)*Q.marginal y ≤ h*Q.law a y) ∧
    ((h:ℝ)*Q.law a y ≤ (((Q.quant h y a).val:ℝ)+1)*Q.marginal y) := by
  rcases (Q.marginal.nn y).eq_or_lt with he|hy
  · have hb := Q.marginal_bound a y
    rw [← he,mul_zero] at hb
    simp [← he,le_antisymm hb ((Q.law a).nn y)]
  exact ⟨(le_div_iff₀ hy).mp (Nat.floor_le
    (div_nonneg (mul_nonneg (by positivity) (FD.nn _ _)) hy.le)),
    ((div_lt_iff₀ hy).mp (Nat.lt_floor_add_one _)).le⟩

variable [DecidableEq A]
def compressed (h : ℕ) : Ch A := table fun a ↦ (Q.law a).map (Q.quant h)
def undo (h : ℕ) := Q.marginal.fibre (Q.quant h)

theorem cell_lower (h : ℕ) (z : Cell A h) (a : A) :
    (z a).val * Q.marginal.map (Q.quant h) z ≤
    (h:ℝ) * (Q.law a).map (Q.quant h) z := by
  rw [FD.map_apply,FD.map_apply,Finset.mul_sum,Finset.mul_sum]
  apply sum_le_sum
  intro y _
  split
  · rename_i he
    rw [← he]
    exact (Q.quant_range h y a).1
  simp

theorem undo_lower (h : ℕ) (a : A) (y : Q.Y) :
    ((Q.quant h y a).val:ℝ)*Q.marginal y ≤
    (h:ℝ)*((Q.law a).map (Q.quant h)).bind (Q.undo h) y := by
  let z := Q.quant h y
  have he : Q.marginal.map (Q.quant h) z * Q.undo h z y = Q.marginal y := by
    refine (Q.marginal.bayes (fun v ↦ FD.pure (Q.quant h v)) z y).trans ?_
    rw [FD.pure_apply,ite_eq_left rfl,mul_one]
  have hu := mul_le_mul_of_nonneg_right (Q.cell_lower h z a) ((Q.undo h z).nn y)
  rw [mul_assoc,he,mul_assoc] at hu
  refine hu.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact single_le_sum (f:=fun i ↦ (Q.law a).map (Q.quant h) i * Q.undo h i y)
    (fun _ _ ↦ mul_nonneg (FD.nn _ _) (FD.nn _ _)) (mem_univ z)

def restore (h : ℕ) (z : Cell A h) : FD Q.Y :=
  (FD.coin (share h) (share_range h)).bind (fun b ↦ if b then Q.undo h z else Q.marginal)

theorem dominates (h : ℕ) (a : A) (y : Q.Y) :
    share h * Q.law a y ≤ ((Q.law a).map (Q.quant h)).bind (Q.restore h) y := by
  let p := (Q.law a).map (Q.quant h)
  have he : p.bind (Q.restore h) y = share h * (p.bind (Q.undo h) y) +
      (1-share h)*Q.marginal y := by
    rw [FD.bind_apply]
    have hs (z : Cell A h) : Q.restore h z y =
        share h*Q.undo h z y+(1-share h)*Q.marginal y := by
      rw [restore,FD.bind_apply,FD.coin_E]
      rfl
    simp only [hs,FD.add,FD.const,FD.mul_left,FD.bind_apply]
  rw [he]
  have hx : (h:ℝ)*Q.law a y ≤ h*p.bind (Q.undo h) y+Q.marginal y := by
    refine (Q.quant_range h y a).2.trans ?_
    rw [add_mul,one_mul]
    exact add_le_add_left (Q.undo_lower h a y) _
  unfold share
  field_simp
  linarith only [hx]

theorem compressed_gain (h : ℕ) (p : FD A) (x : Ch A) :
    share h * Q.gain p x - 1 ≤ (Q.compressed h).gain p x := by
  let k := fun a ↦ ((Q.law a).map (Q.quant h)).bind (Q.restore h)
  have hd : table k ≤ Q.compressed h := ⟨Q.restore h,fun _ ↦ rfl⟩
  exact (gain_dominated p x Q.law k (share_range h) (Q.dominates h)).trans (gain_mono p hd x)

end Ch
end
end Capacity

