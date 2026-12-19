module
public import Occupy.Eligible
public import Occupy.Ordered

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {n d m k l h L M j : ℕ}
variable {T U V : Pattern n d m k} {a b : Edge n d m k}
variable {X : Rep n d m k l} {D : Rep n d m k h}
variable {C : Type} [Fintype C] [DecidableEq C] {w : C → ℕ}
variable {e : Ports n d ≃ Ports m k}
variable (p : Paint n d m k w)

open scoped Classical

/-- Ordered selections of isolated cycles, excluding marked vertices.
    An extra indicator gives the same recursion at every depth. -/
def packet (L : ℕ) (u : ℕ → ℝ) (j : ℕ) (T : Pattern n d m k)
    (e : Ports n d ≃ Ports m k) :=
  if Clean L T e then ord j (isolated L e T) (fun R => u (spanLen R)) else 0

def generating (L : ℕ) (u : ℕ → ℝ) (e : Ports n d ≃ Ports m k) :=
  ∏ R ∈ isolated L e ∅, (1+u (spanLen R))

namespace Paint

omit [Fintype C] in
theorem packet_step (L : ℕ) (u : ℕ → ℝ) (j : ℕ) (ht : Thin T) (he : e ∈ box p.f p.g) :
    packet L u (j+1) T e = ∑ R ∈ p.ready L T, u (spanLen R) *
      (if ∀ a ∈ R, e a.1 = a.2 then packet L u j (T ∪ R) e else 0) := by
  let G (R : Pattern n d m k) := u (spanLen R) *
    (if ∀ a ∈ R, e a.1 = a.2 then packet L u j (T ∪ R) e else 0)
  have heq (R) (hr : R ∈ p.ready L T) (hg : G R ≠ 0) :
      Clean L T e ∧ R ∈ isolated L e T := by
    obtain ⟨hs,ha,_⟩ := (p.in_ready).mp hr
    have hc : Clean L (T ∪ R) e := by
      by_contra hn
      simp [G,packet,hn] at hg
    have hb : assigned R e := by
      by_contra hn
      unfold assigned at hn
      exact hg (by simp only [G,ite_eq_right hn,mul_zero])
    obtain ⟨h,h'⟩ := hc.split ht hs ha
    exact ⟨h,in_isolated.mpr ⟨hs,hb,h',ha⟩⟩
  by_cases h : Clean L T e
  · have hset : isolated L e T ⊆ p.ready L T := by
      intro R hr
      obtain ⟨hs,hg,_,ha⟩ := in_isolated.mp hr
      exact p.in_ready.mpr ⟨hs,ha,(Valid.of_assigned hg (in_box.mp he)).colors⟩
    rw [packet,ite_eq_left h,ord_rec]
    refine Eq.trans ?_ (sum_subset hset (f:=G) (fun R hr hg => by
      by_contra hn; exact hg (heq R hr hn).2))
    refine sum_congr rfl fun R hr => ?_
    obtain ⟨_,hg,hc,_⟩ := in_isolated.mp hr
    unfold G
    unfold assigned at hg
    rw [ite_eq_left hg,packet,ite_eq_left (h.add hc),isolated_erase hr]
  · rw [packet,ite_eq_right h]
    exact (sum_eq_zero (f:=G) fun R hr => by by_contra hn; exact h (heq R hr hn).1).symm

def ordered (L : ℕ) (u : ℕ → ℝ) (j : ℕ) (T : Pattern n d m k) :=
  inflation p.f T * av (extW p.f p.g T) (packet L u j T)

theorem ordered_step (L : ℕ) (u : ℕ → ℝ) (j : ℕ) (ht : Thin T) (hv : Valid T p.f p.g) :
    p.ordered L u (j+1) T =
      ∑ R ∈ p.ready L T, u (spanLen R) * baseProb p.f R * p.ordered L u j (T ∪ R) := by
  rw [ordered,av_congr (fun e h => p.packet_step L u j ht (in_extW.mp h).1),av_sum,mul_sum]
  apply sum_congr rfl
  intro R hr
  obtain ⟨hs,ha,hc⟩ := p.in_ready.mp hr
  have he := ha.valid hv (hs.1.valid hc)
  rw [mul_av,mul_left_comm,he.insert_average ha.disjoint p.balanced p.pop_pos,ordered,mul_assoc]
end Paint
end
end Occupy
