module
public import Profiles.Transfer
public import Profiles.Attainment

@[expose] public section
namespace Profiles
open Real Finset Filter Topology
noncomputable section
open Sockets Selection
variable {X Y I J A B T U S Q : Type} {a b c d : ℝ} {k m n : ℕ}
variable [Fintype Q]

variable {s : ℝ} [DecidableEq T]
variable {Z : Type} {L : Filter Z} {G H : Z → Experiment T Q b}
  {P : Population T Q b} {size : Z → ℝ} {hs : ∀ z, 0 < size z}

theorem count_repeat [Fintype X] (m : ℕ) (u : X → A) (i : A) :
    count (fun x : Fin m × X => u x.2) i = m * count u i := by
  classical
  simp only [count_eq,card_filter,Fintype.sum_prod_type]
  change ∑ _ : Fin m, (∑ x : X, if u x = i then 1 else 0) = _
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

namespace Packet
variable (B : Packet T Q b)

def copies (m : ℕ) : Experiment T Q b where
  X := Wire m B.d
  Y := Wire m B.m
  S := Wire m B.k
  a := fun x => B.a x.2
  r := fun y => B.r y.2
  tag := kind m B.t
  plan := B.expand m

omit [DecidableEq T] in
theorem count_copies (m : ℕ) (l : T) : count (B.copies m).tag l = m * count B.t l :=
  count_repeat m B.t l

end Packet

omit [DecidableEq T] in
theorem repeated {d₀ : A → Slots T} {v : ℕ → ℝ} (hv : ∀ i, 0 < v i)
    {j : ℕ → ℕ} (u : ∀ n, Fin (j n) → A) (p : Stock d₀)
    (hu : Tendsto (fun n => Stock.of d₀ (u n) (hv n)) atTop (𝓝 p))
    {m : ℕ × Z → ℕ}
    (hm : Tendsto (fun w => (m w:ℝ) / size w.2 * v w.1) (atTop.curry L) (𝓝 1)) :
    Tendsto (fun w : ℕ × Z => Stock.of d₀ (fun x : Fin (m w) × Fin (j w.1) =>
      u w.1 x.2) (hs w.2)) (atTop.curry L) (𝓝 p) := by
  have he := hu.comp (tendsto_fst.mono_left (curry_le_prod (m := L)))
  refine p.tendsto (fun a => ?_) ?_
  · rw [← one_mul (p.wt a)]
    apply (hm.mul ((Stock.wt_ct a).continuousAt.tendsto.comp he)).congr'
    filter_upwards with w
    simp only [Function.comp_def,Stock.of,count_repeat,Nat.cast_mul]
    have := hv w.1
    field_simp
  · rw [← one_mul p.total]
    apply (hm.mul (Stock.total_ct.continuousAt.tendsto.comp he)).congr'
    filter_upwards with w
    simp only [Function.comp_def,Stock.total,Stock.of_eval,Fintype.sum_prod_type,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have := hv w.1
    field_simp

end
end Profiles

