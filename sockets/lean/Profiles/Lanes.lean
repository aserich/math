module
public import Profiles.Counting

@[expose] public section
namespace Profiles
open Real Finset Filter Topology
noncomputable section
open Sockets Selection
variable {X Y I J A B T U S Q : Type} {a b c d : ℝ} {k m n : ℕ}
variable {Z : Type} {L : Filter Z} {w v : I → ℝ} {μ ν : Z → I → ℝ}
variable {d₀ : A → Slots T} {u : A → ℝ}

variable [DecidableEq T] [Fintype X] {t : X → A} {r : Fin k → T} {s : ℝ}

theorem lane_formula (p : Names (d₀ ∘ t) r) (h : 0 < s) (i : Fin k)
    (F : Fin k → ℝ) (G : ∀ a, Fin (d₀ a).degree → ℝ)
    (hf : ∀ j l, F (p.number ⟨j,l⟩) = G (t j) l) :
    (routes r i).E F =
      (Stock.of d₀ t h).eval (fun a =>
        ∑ j, if (d₀ a).tag j = r i then G a j else 0) / (Stock.of d₀ t h).quota (r i) := by
  rw [routes,lottery_E,Stock.of_eval,Stock.of_quota,div_div_div_cancel_right₀ h.ne',
    ← p.count_eq,count_eq]
  unfold lane
  rw [sum_filter,← p.number.sum_comp,Fintype.sum_sigma]
  exact congrArg (· / _) (sum_congr rfl fun j _ =>
    sum_congr rfl fun l _ => by rw [hf,p.tag];rfl)

namespace Packet
variable [Fintype Q] (B : Packet T Q b)
variable (hb : 1 ≤ b) (ht : B.active) (h : 0 < s) (x : T → Trial Q)

omit [DecidableEq T] in
theorem ask_inj (i) : Function.Injective (B.ask i) := by
  intro j l he
  exact Fin.ext (congrArg (fun z : Pins (Check.toSlots ∘ B.r) => z.2.val)
    (B.wiring.rows.number.injective he))

omit [DecidableEq T] in
theorem ask_tag (i) : B.t ∘ B.ask i = (B.r i).tag :=
  funext fun j => B.wiring.rows.tag ⟨i,j⟩

omit [DecidableEq T] in
theorem H_same (i) :
    H (B.P.fac i) (x ∘ B.t) = (B.r i).value x := by
  refine (restrict_H (B.ask_inj i) (B.r i).ok.toRegular (x ∘ B.t)).trans ?_
  rw [Function.comp_assoc,B.ask_tag];rfl

omit [DecidableEq T] in
theorem fac_same (i j) :
    Same (B.P.factors 1 (x ∘ B.t) (B.ask i j)) ((B.r i).sent x j) := by
  rw [Profile.factors,B.check_at,sub_self,zero_smul,one_smul,zero_add]
  have he := restrict_message (B.ask_inj i) (B.r i).ok.toRegular (x ∘ B.t) j
  rw [Function.comp_assoc,B.ask_tag] at he
  exact he

theorem incoming (i : Fin B.k) :
    Same (B.P.received 1 (x ∘ B.t) i) ((B.pop hb ht h).feed x (B.t i)) := by
  constructor
  intro F hF
  rw [Population.feed_formula _ _ _ hF]
  exact lane_formula B.wiring.rows h i (fun j => B.P.factors 1 (x ∘ B.t) j F)
    (fun r j => r.sent x j F) (fun j l => (B.fac_same x j l).test _ hF)

end Packet

end
end Profiles

