module
public import Occupy.Isolated
public import Occupy.ColorTrace

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {n d m k l h L M j : ℕ}
variable {T U V : Pattern n d m k} {a b : Edge n d m k}
variable {X : Rep n d m k l} {D : Rep n d m k h}
variable {C : Type} [Fintype C] [DecidableEq C] {w : C → ℕ}
variable {e : Ports n d ≃ Ports m k}

/-- The two ensembles use respectively one and two colors. Each factor
    has exactly w(c) ports of color c, in arbitrary order. -/
structure Paint (n d m k : ℕ) {C : Type} [DecidableEq C] (w : C → ℕ) where
  vertex : Fin n → C
  factor : Fin m → Fin k → C
  var_count : ∀ c, d * pop vertex c = m * w c
  fac_count : ∀ i c, pop (factor i) c = w c
  hd : 0 < d
  hm : 0 < m
  hw : ∀ c, 0 < w c

theorem sum_pop {I : Type} [Fintype I] (v : I → C) : ∑ c, pop v c = Fintype.card I := by
  simp only [pop_sum]
  rw [sum_comm]
  simp

namespace Paint
variable (p : Paint n d m k w)

def f (i : Ports n d) := p.vertex i.1
def g (j : Ports m k) := p.factor j.1 j.2

omit [Fintype C] in
theorem f_pop (c : C) : pop p.f c = m * w c := by
  rw [pop_sum,Fintype.sum_prod_type,← p.var_count,pop_sum,mul_sum]
  exact sum_congr rfl fun i _ => port_sum d (if p.vertex i = c then 1 else 0)

omit [Fintype C] in
theorem g_pop (c : C) : pop p.g c = m * w c := by
  have he : pop p.g c = ∑ i, pop (p.factor i) c := by
    simp only [pop_sum,Fintype.sum_prod_type]; rfl
  simp [he,p.fac_count]

omit [Fintype C] in
theorem balanced (c : C) : pop p.f c = pop p.g c := (p.f_pop c).trans (p.g_pop c).symm

omit [Fintype C] in
theorem lower (c : C) : m ≤ pop p.f c := by
  rw [p.f_pop]
  exact Nat.le_mul_of_pos_right _ (p.hw c)

omit [Fintype C] in
theorem pop_pos (c : C) : 0 < pop p.f c := p.hm.trans_le (p.lower c)

include p in
theorem total : ∑ c, w c = k := by
  let i : Fin m := ⟨0,p.hm⟩
  simp_rw [← p.fac_count i]
  rw [sum_pop,Fintype.card_fin]

include p in
theorem size : d*n=m*k := by
  have h := sum_congr (s₁:=univ) rfl (fun c _ => p.var_count c)
  rw [← mul_sum,← mul_sum,sum_pop,p.total,Fintype.card_fin] at h
  exact h

include p in
theorem n_le : n ≤ m*k := by rw [← p.size]; exact Nat.le_mul_of_pos_left _ p.hd

theorem ne : (box p.f p.g).Nonempty := card_pos.mp (box_pos p.balanced)
end Paint
end
end Occupy
