module
public import Sockets.PriorSample

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} {n k m d N j l : ℕ} {a b C c t δ ε : ℝ}
  {tag : Fin k → Y} {i u : Fin k} {r z : Fin n} {D E : Fin k → Rate Q}
variable [Fintype S] {M : Model S Q k} {A A' : Sheet Q k n} {e σ τ : Design n tag}
  {K L : Rate (Config S n)} {p : Dist S} {q : Dist (Config S n)}

variable [DecidableEq Y] [Fintype Q] {w : Fin k → Wire n k} {f : Config Q k → ℝ}

variable [NeZero n]

theorem row_mix (tag : Fin k → Y) (r : Fin n) (g : (Fin k → Wire n k) → ℝ)
    (hc : 0 ≤ C) (h : ∀ w, |g w| ≤ C) :
    |(wireLaw n tag).E (fun e => g fun i => e.val (r,i)) -
      (joint (allSlots n tag)).E g| ≤ 2*C * (k * (k*(n:ℝ)⁻¹)) := by
  let s := fun i : Fin k => (r,i)
  have he (e : Design n tag) :
      (joint (allSlots n tag)).E (fun w => g (e.val ∘ w)) = (joint (allSlots n tag)).E g := by
    refine (joint_transform_E (allSlots n tag) (fun _ => e.val) g).trans ?_
    simp only [allSlots_image]
  have hs : Function.Injective s := fun _ _ e => congrArg Prod.snd e
  have ht := free_draw (tag := tag) univ_nonempty hs (fun i => mem_univ _)
    hc (fun _ => g) (fun _ => h) (fun _ _ _ _ => rfl)
  change |(wireLaw n tag).E (fun e => g (e.val ∘ s)) -
    (wireLaw n tag).E (fun e => (joint (allSlots n tag)).E (fun w => g (e.val ∘ w)))| ≤ _ at ht
  simp only [he,Dist.const,card_univ,Fintype.card_fin] at ht
  exact ht

omit [Fintype Q] in
theorem prior_average (M : Model S Q k) (hc : 0 ≤ C) (h : ∀ z, |f z| ≤ C)
    (n : ℕ) [NeZero n] (tag : Fin k → Y) :
    |(joint (allSlots n tag)).E (fun w => (iid M.prior n).E (fun z => f (select M w z))) -
      (joint (allSlots n tag)).E (fun w =>
        (iid M.prior k).E (fun z => f fun i => M.port (w i).2 (z i)))| ≤
      2*C * (k * (k*(n:ℝ)⁻¹)) := by
  let F (w : Fin k → Wire n k) := (iid M.prior n).E (fun z => f (select M w z))
  let G (w : Fin k → Wire n k) :=
    (iid M.prior k).E (fun z => f fun i => M.port (w i).2 (z i))
  have he (w) (_ : joint (allSlots n tag) w ≠ 0) : |F w - G w| ≤ 2*C :=
    (abs_sub _ _).trans ((add_le_add ((iid M.prior n).abs_bound (fun _ => h _))
      ((iid M.prior k).abs_bound fun _ => h _)).trans_eq (two_mul _).symm)
  have ha := on_fresh (allSlots n tag) Prod.fst (fun _ _ => False)
    (inv_nonneg.mpr (Nat.cast_nonneg n)) (le_refl 0) (by positivity)
    (fun i y => (allSlots_first n tag i y).le)
    (fun _ => by simp) (fun _ _ hi _ => prior_use M hi f) he
  simpa only [zero_add,Fintype.card_fin] using! ha

theorem row_average (M : Model S Q k) (hr : M.routing = routes tag)
    (hc : 0 ≤ C) (h : ∀ z, |f z| ≤ C) (r : Fin n) :
    |(wireLaw n tag).E (fun e => (iid M.prior n).E fun z => f (readRow M e r z)) -
      (joint (slotPrior M)).E f| ≤ 4*C*k*k*(n:ℝ)⁻¹ := by
  let g (w : Fin k → Wire n k) := (iid M.prior n).E fun z => f (select M w z)
  have ha := row_mix tag r g hc fun _ => (iid M.prior n).abs_bound fun _ => h _
  have hb := prior_average M hc h n tag
  rw [independent_cost M hr] at hb
  refine (abs_sub_le _ ((joint (allSlots n tag)).E g) _).trans ((add_le_add ha hb).trans_eq ?_)
  ring

end
end Sockets

