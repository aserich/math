module
public import Sockets.Extension

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Y : Type} {n k : ℕ} {tag : Fin k → Y} {i j : Fin k}
  {e v : Design (n+1) tag} {x y : Wire n k} {a b C δ : ℝ} {w : Fin k → Wire (n+1) k}
  {f : Design (n+1) tag → ℝ}

def fillOrigin (tag : Fin k → Y) (w : Fin k → Wire (n+1) k) : Design (n+1) tag := by
  classical
  exact if h : ∃ e : Design (n+1) tag, origins e = w then h.choose else 1

theorem fillOrigin_spec (hi : Function.Injective (Prod.fst ∘ w))
    (ht : ∀ i, tag (w i).2 = tag i) : origins (fillOrigin tag w) = w := by
  have hw : Function.Injective w := fun i j h => hi (congrArg Prod.fst h)
  obtain ⟨e,he,_,_⟩ := placement (t := kind (n+1) tag) (P := fun _ => True) hw
    (show Function.Injective (fun i : Fin k => ((0 : Fin (n+1)),i)) from
      fun _ _ h => congrArg Prod.snd h)
    ht (fun _ => trivial) (fun _ => trivial)
  have hz : ∃ e : Design (n+1) tag, origins e = w :=
    ⟨e,funext fun i => (origins_at e i).mpr (he i)⟩
  rw [fillOrigin,dite_eq_left hz]
  exact hz.choose_spec

theorem fillOrigin_avg (f : Design (n+1) tag → ℝ) :
    (wireLaw (n+1) tag).E (fun e => orbitAvg f (fillOrigin tag (origins e))) =
      (wireLaw (n+1) tag).E f := by
  have he (e : Design (n+1) tag) : orbitAvg f (fillOrigin tag (origins e)) = orbitAvg f e := by
    refine orbitAvg_eq _ ?_
    have h : ∃ u : Design (n+1) tag, origins u = origins e := ⟨e,rfl⟩
    rw [fillOrigin,dite_eq_left h]
    exact h.choose_spec
  simp only [he]
  unfold orbitAvg
  rw [Dist.swap]
  exact ((wireLaw n tag).eq (g := fun _ => (wireLaw (n+1) tag).E f)
    fun g => mean_left (embedDesign g) f).trans (Dist.const _ _)

variable [DecidableEq Y]

/-- Recover the full average from a calculation at one design per profile
    of preimages. The variation of the conditional average is O(k) even
    when preimages collide at one factor. -/
theorem exchange_bound (hc : 0 ≤ C) (h : SwapBound f C)
    (g : (Fin k → Wire (n+1) k) → ℝ)
    (hg : ∀ w, (∀ i, tag (w i).2 = tag i) → ∃ v, g w = orbitAvg f v)
    (he : ∀ w, (∀ i, tag (w i).2 = tag i) → Function.Injective (Prod.fst ∘ w) →
      ∀ e : Design (n+1) tag, origins e = w → orbitAvg f e = g w) :
    |(wireLaw (n+1) tag).E f - (joint (randomSlot (n+1) tag)).E g| ≤
      (3*(k:ℝ)^3*C) / ((n:ℝ)+1) := by
  let F (w : Fin k → Wire (n+1) k) := orbitAvg f (fillOrigin tag w)
  let A := orbitAvg f 1
  have hu := preimage_cost (n := n+1) tag 0 (C := k*C) (by positivity)
    (fun w => F w - A) (fun _ => orbitAvg_range h _ _)
  change |(wireLaw (n+1) tag).E (fun e => F (origins e)-A) - _| ≤ _ at hu
  rw [Dist.sub,Dist.const,Dist.sub,Dist.const,sub_sub_sub_cancel_right,
    show (wireLaw (n+1) tag).E (fun e => F (origins e)) = (wireLaw (n+1) tag).E f from
      fillOrigin_avg f] at hu
  have ht (w) (hw : joint (randomSlot (n+1) tag) w ≠ 0) : ∀ i, tag (w i).2 = tag i :=
    fun i => randomSlot_tag (joint_supported hw i)
  have hv := on_fresh (randomSlot (n+1) tag) Prod.fst (fun _ _ => False)
    (a := ((n+1:ℕ):ℝ)⁻¹) (by positivity) (le_refl 0) (C := k*C) (by positivity)
    (fun i y => (randomSlot_row _ _ y).le) (fun _ => by simp)
    (f := F) (g := g)
    (fun w hw hi _ => he w (ht _ hw) hi _ (fillOrigin_spec hi (ht _ hw)))
    (fun w hw => by
      obtain ⟨v,hv⟩ := hg w (ht _ hw)
      rw [hv]
      exact orbitAvg_range h _ _)
  refine (abs_sub_le _ _ _).trans ((add_le_add hu hv).trans_eq ?_)
  rw [Fintype.card_fin,Nat.cast_succ]
  ring

end
end Sockets

