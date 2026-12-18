module
public import OnePool.SyndromeCost

@[expose] public section
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
noncomputable section
namespace Codes.Density

namespace Repeated
variable {k d m n : ℕ} (v : Fin k → Fin d) (w : Fin k → Fin m)
  (L : Fin d → Rate Bool)
  (hL : ∀ i, Chan (L i) 2)

variable [NeZero k] [NeZero d]

def penalty (w : Fin k → Fin m) (x : Belief) :=
  ∑ r, (((atCheck w r).card:ℝ)-1) * checkCost (atCheck w r).card x

def paperJ (x : Belief) := ((d:ℝ) * (scheme v w).energy L x - penalty w x) / log 2

def emptyCharge (w : Fin k → Fin m) :=
  ∑ r, if (atCheck w r).card = 0 then log 2 else 0

theorem node_sum (f : Fin d → ℝ) :
    (d:ℝ) * (Selection.Dist.uniform (Fin d)).E f = ∑ a, f a := by
  rw [Selection.Dist.uniform_E,Fintype.card_fin,mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne d)]

theorem charge_sum (f : Fin m → ℝ) :
    (d:ℝ) * ((scheme v w).mean * (scheme v w).ρ.E f) =
    ∑ r, (atCheck w r).card * f r := by
  rw [scheme_mean,show (scheme v w).ρ = (Selection.Dist.uniform (Fin k)).image w from rfl,
    Selection.Dist.image_E,Selection.Dist.uniform_E,Fintype.card_fin,by_degree]
  have hk := NeZero.pos k
  have hd := NeZero.pos d
  field_simp

theorem penalty_eq (x : Belief) :
    (d:ℝ) * (scheme v w).tax x = penalty w x + emptyCharge w := by
  rw [Scheme.tax,charge_sum,penalty,emptyCharge,← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [show (scheme v w).j r = (atCheck w r).card-1 from rfl]
  cases (atCheck w r).card with
  | zero => simp [checkCost_zero]
  | succ j =>
    simp only [Nat.add_sub_cancel,Nat.cast_succ,Nat.succ_ne_zero,↓reduceIte]
    field_simp
    ring

theorem offset_eq : d * (scheme v w).offset L = shift m L + emptyCharge w := by
  rw [Scheme.offset,mul_sub,charge_sum,show (scheme v w).α =
    Selection.Dist.uniform (Fin d) from rfl,node_sum,sum_sub_distrib,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]
  have he : (∑ r, (atCheck w r).card * (log 2 / ((scheme v w).j r + 1:ℝ))) =
      (m:ℝ) * log 2 - emptyCharge w := by
    have hm : (m:ℝ)*log 2 = ∑ _ : Fin m, log 2 := by simp
    rw [hm,emptyCharge,← sum_sub_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [show (scheme v w).j r = (atCheck w r).card-1 from rfl]
    cases (atCheck w r).card with
    | zero => simp
    | succ j =>
      simp only [Nat.add_sub_cancel,Nat.cast_succ,Nat.succ_ne_zero,↓reduceIte]
      rw [mul_div_cancel₀ _ (by positivity),sub_zero]
  rw [he,shift]
  ring

theorem affine (hL : ∀ i, Chan (L i) 2) (u : Belief) :
    d * (functional (typed v w L) u / log 2) = shift m L / log 2 + paperJ v w L u := by
  rw [functional_eq,Scheme.variation _ _ hL,← mul_div_assoc,mul_add,offset_eq,
    Scheme.J,mul_sub,penalty_eq,paperJ]
  ring
end Repeated
end Codes.Density
