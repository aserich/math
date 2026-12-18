module
public import OnePool.ParityPacket

@[expose] public section
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
noncomputable section
namespace Codes.Density

open Profiles
open scoped Classical
section
variable {X I Z : Type} [Fintype I] (D : X → Slots Unit) (g : I → X) (p : I → ℝ)
  (hp : ∀ i, 0 ≤ p i)

def weights (x : X) := ∑ i, if g i = x then p i else 0
theorem finite_push (f : X → ℝ) :
    HasSum (fun x => weights g p x * f x) (∑ i, p i * f (g i)) := by
  refine (hasSum_sum (s:=univ) (f:=fun i x => if g i = x then p i * f (g i) else 0)
    (fun i _ => hasSum_ite_eq' (g i) (p i * f (g i)))).congr_fun fun x => ?_
  rw [weights,sum_mul]
  apply sum_congr rfl
  intro i _
  split <;> simp_all only [zero_mul]

def stock : Stock D :=
  ⟨weights g p,fun _ => sum_nonneg fun i _ => ite_nonneg (hp i) le_rfl,
    (finite_push g p fun x => (D x).size).summable⟩

theorem quota (l : Unit) : (stock D g p hp).quota l = ∑ i, p i * (D (g i)).degree := by
  rw [Stock.quota]
  have he (x : X) : (D x).qty l = (D x).degree := by
    rw [← Slots.sum_qty]
    simp
  simp_rw [he]
  exact (finite_push g p fun x => (D x).degree).tsum_eq

theorem stock_limit {t : Filter Z} {F : Z → Stock D} {w : Z → I → ℝ}
    (hw : ∀ z f, (F z).eval f = ∑ i, w z i * f (g i))
    (ht : ∀ i, Tendsto (fun z => w z i) t (𝓝 (p i))) :
    Tendsto F t (𝓝 (stock D g p hp)) := by
  have he (f) : Tendsto (fun z => (F z).eval f) t (𝓝 ((stock D g p hp).eval f)) := by
    have hl := (finite_push g p f).tsum_eq
    change Tendsto _ _ (𝓝 (∑' x, weights g p x * f x))
    simp only [hw,hl]
    exact tendsto_finsetSum _ fun i _ => (ht i).mul_const _
  refine (stock D g p hp).tendsto (fun a => ?_) (he _)
  have hc (Q : Stock D) : Q.eval (fun b => if a = b then 1 else 0) = Q.wt a := by
    simp [Stock.eval]
  simpa only [hc] using he (fun b => if a = b then 1 else 0)
end

variable {A R : Type} [Fintype A] [Fintype R] {V : A → ℕ} {K : R → ℕ}
variable {L : A → Rate Bool} (h : ∀ a, Block (L a) 2)
namespace Counts
variable (C : Counts V K)

def pop : Population Unit Bool 2 where
  ge := by norm_num
  left := stock Owner.toSlots (bitType V h) C.p C.p.nn
  right := stock Profiles.Check.toSlots (parity ∘ K) C.c C.nn
  pos l := by rw [quota]; exact C.pos
  balance l := by rw [quota,quota]; exact C.balance.symm
end Counts

namespace Lists
variable (D : Lists V K)

theorem left_sum {m : ℕ} (hm : 0 < (m:ℝ)*D.d) (f : Owner Unit Bool 2 → ℝ) :
    (((D.packet h).copies m).left hm).eval f = ∑ i, D.counts.p i * f (bitType V h i) := by
  rw [Experiment.left,Stock.of_eval]
  change ((∑ x : Fin m × Fin D.d, f (bitType V h (D.a x.2))) / _) =
    D.bits.E (fun i => f (bitType V h i))
  have hd := NeZero.pos D.d
  have he : 0 < (m:ℝ) := pos_of_mul_pos_left hm (by positivity)
  rw [D.bits_eq,Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem right_sum {m : ℕ} (hm : 0 < (m:ℝ)*D.d) (f : Profiles.Check Unit Bool 2 → ℝ) :
    (((D.packet h).copies m).right hm).eval f = ∑ i, D.counts.c i * f (parity (K i)) := by
  rw [Experiment.right,Stock.of_eval]
  change ((∑ x : Fin m × Fin D.m, f (parity (K (D.r x.2)))) / _) =
    ∑ i, freq D.r D.d i * f (parity (K i))
  have hd := NeZero.pos D.d
  have he : 0 < (m:ℝ) := pos_of_mul_pos_left hm (by positivity)
  rw [freq_sum D.r D.d (fun i => f (parity (K i))),Fintype.sum_prod_type]
  simp only [sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

end Lists
end Codes.Density
