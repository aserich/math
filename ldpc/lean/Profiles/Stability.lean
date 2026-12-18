module
public import Profiles.Kept

@[expose] public section
namespace Profiles
open Real Finset Filter Topology
noncomputable section
open Sockets Selection
variable {X Y I J A B T U S Q : Type} {a b c d : ℝ} {k m n : ℕ}
variable {Z W P R : Type}

variable [Fintype Q] {a : X → Owner T Q b} {r : Y → Check T Q b}
  {a' : Z → Owner T Q b} {r' : W → Check T Q b} {t : S → T} {u : R → T}

namespace Plan
variable [Fintype I] [Fintype J] [Fintype R]
  (P₀ : Plan a r t) (P₁ : Plan a' r' u) (v : Match a a' I) (w : Match r r' J)
  {e : Deck t} {e' : Deck u} {f g : Includes t u}

variable [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype S] [Fintype Y] [Fintype W]

include w in
/-- Comparison on the actual random matching. The common lists can
    ignore whole types. Only the total mass of missing sockets enters. -/
theorem stability (q : Quantity) (hb : 0 ≤ b) (h : ∀ l, count t l ≤ count u l) :
    |P₀.average q - P₁.average q| ≤
      4*b*((Fintype.card X:ℝ) + Fintype.card Z - 2*Fintype.card I +
        (Fintype.card Y + (Fintype.card W:ℝ) - 2*Fintype.card J) +
        2*(Fintype.card R - ∑ i, ((a (v.left i)).degree:ℝ))) := by
  obtain ⟨f,hv⟩ := ports Owner.toSlots v P₀.vars P₁.vars h
  obtain ⟨g,hw⟩ := ports Check.toSlots w P₀.rows P₁.rows h
  obtain ⟨p,hp,hp',hp''⟩ := f.couple g
  rw [average,average,← hp,← hp',← Selection.Dist.sub]
  apply abs_average
  intro z hz
  obtain ⟨B,hB,hk⟩ := P₀.kept P₁ v w hv hw (hp'' z hz)
  let e : B ↪ J := ⟨Subtype.val,Subtype.val_injective⟩
  have he := q.compare (P₀.places z.1) (P₁.places z.2) v (w.part e)
    (fun j => hk _ j.property)
  rw [Fintype.card_coe] at he
  exact he.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

end Plan

end
end Profiles

