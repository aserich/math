module
public import Erasure.LinearChange
public import Sockets.Variation

@[expose] public section
namespace OnePool.Erasure
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section
variable {n k d m : ℕ} {v : Fin k → Fin d} {w : Fin k → Fin m}
    {σ : Matching n k} {ε a b : ℝ} {x y : Words n d}
open scoped Classical
variable {s : Mask n d} {j : Fin n × Fin d}

theorem erased_variance (v : Fin k → Fin d) (w : Fin k → Fin m)
    (σ : Matching n k) (h : ε ∈ Probability) :
    spread (eraseMask h n d).E (nullity v w σ) ≤ (n:ℝ)*d := by
  let e : (Fin n × Fin d) ≃ Fin (n*d) := finProdFinEquiv
  have he : (iid (coin h) (n*d)).image (fun z => z ∘ e) = eraseMask h n d :=
    joint_change (fun _ => coin h) e.symm
  let G := fun z => nullity v w σ (z ∘ e)
  have hc : ∀ z i x, |G z - G (Function.update z i x)| ≤ 1 := by
    intro z i x
    have hu : Function.update z i x ∘ e = Function.update (z ∘ e) (e.symm i) x := by
      funext a
      by_cases ha : a = e.symm i
      · simp [ha]
      have ht : e a ≠ i := fun h => ha (e.eq_symm_apply.mpr h)
      simp [ha,ht]
    unfold G
    rw [hu]
    exact bit_change _ _ _ _ _ _
  rw [← he,spread,Selection.Dist.image_E,Selection.Dist.image_E]
  simpa only [G,sub_le_iff_le_add,add_comm,Nat.cast_mul,one_pow,mul_one] using iid_variance (coin h) hc

def deckValue (v : Fin k → Fin d) (w : Fin k → Fin m) (h : ε ∈ Probability)
    (e : Design n (fun _ : Fin k => ())) :=
  (eraseMask h n d).E (nullity v w e.val)

theorem deck_bound (v : Fin k → Fin d) (w : Fin k → Fin m) (h : ε ∈ Probability) :
    SwapBound (deckValue (n := n) v w h) 2 := by
  intro e z x y hh
  have he : (e * trade hh * z).val = (Equiv.swap (e.val x) (e.val y)) * (e*z).val := by
    ext1 i
    rw [deck_mul,deck_mul,Equiv.Perm.mul_apply,deck_mul]
    by_cases hx : z.val i = x
    · rw [hx,trade_first,Equiv.swap_apply_left]
    by_cases hy : z.val i = y
    · rw [hy,trade_last,Equiv.swap_apply_right]
    rw [trade_off hh hx hy,Equiv.swap_apply_of_ne_of_ne
      (fun he => hx (e.val.injective he)) (fun he => hy (e.val.injective he))]
  unfold deckValue
  rw [he,← Selection.Dist.sub]
  exact Selection.Dist.abs_bound _ fun _ => wiring_change _ _ _ _ _ _

theorem swap_variance (v : Fin k → Fin d) (w : Fin k → Fin m) (h : ε ∈ Probability) (n : ℕ) :
    spread (Selection.Dist.uniform (Matching n k)).E
      (fun σ => (eraseMask h n d).E (nullity v w σ)) ≤ (n:ℝ)*k*4 := by
  let e := equivMatching n (fun _ : Fin k => ())
  have he (f : Design n (fun _ : Fin k => ()) → ℝ) :
      (Selection.Dist.uniform (Matching n k)).E (fun σ => f (e σ)) =
        (shuffle _).E f := by
    rw [shuffle,Selection.Dist.uniform_E,Selection.Dist.uniform_E,Equiv.sum_comp e,
      Fintype.card_congr e]
  have hu := (deck_bound (n := n) v w h).variance
  rw [spread,← he,← he] at hu
  norm_num [Wire] at hu
  exact sub_le_iff_le_add.mpr hu


theorem spread_bound (v : Fin k → Fin d) (w : Fin k → Fin m) (h : ε ∈ Probability) (n : ℕ) :
    spread (mean k d n h ∘ Function.curry) (Function.uncurry (nullity v w)) ≤
      (n:ℝ)*(d+4*k) := by
  let p := Selection.Dist.uniform (Matching n k)
  have he := (atoms p).decompose (fun _ => (eraseMask h n d).E) (nullity v w)
  have hh := p.mono (fun σ => erased_variance v w σ h)
  rw [p.const] at hh
  rw [show (n:ℝ)*(d+4*k) = n*d + n*k*4 by ring]
  exact he.trans_le (add_le_add hh (swap_variance v w h n))

end
end OnePool.Erasure
