module
public import Occupy.PairPorts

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

def traceMass (d k q l : ℕ) :=
  ((d:ℝ)-1)^l * (((k:ℝ)-1)^l + ((q:ℝ)-1)*(-1:ℝ)^l)

namespace Paint
open scoped Classical
variable [NeZero l]

def palette (X : Rep n d m k l) (i : ZMod l) := p.vertex (X.v i)

def localList (t : ZMod l → C) := Fintype.piFinset
  (fun i => p.localSet (t i) (t (i+1)))

def tries (l : ℕ) [NeZero l] := univ.filter (fun X : Rep n d m k l =>
  X ∈ p.localList (p.palette X))

def cost (m : ℕ) (w : C → ℕ) (t : ZMod l → C) := ∏ i, ((m * (w (t i):ℝ))^2)⁻¹

def trial (X : Rep n d m k l) := cost (m:=m) (w:=w) (p.palette X)

omit [Fintype C] in
theorem local_palette {X : Rep n d m k l} {t : ZMod l → C}
    (h : X ∈ p.localList t) : p.palette X = t :=
  funext fun i => (mem_filter.mp (Fintype.mem_piFinset.mp h i)).2.1

omit [Fintype C] in
theorem try_fiber (t : ZMod l → C) :
    (p.tries l).filter (fun X => p.palette X = t) = p.localList t := by
  ext X
  rw [mem_filter,tries,mem_filter,and_iff_right (mem_univ _)]
  exact ⟨fun h => h.2 ▸ h.1,fun h => ⟨by rwa [p.local_palette h],p.local_palette h⟩⟩

omit [Fintype C] in
theorem local_total (t : ZMod l → C) :
    (∑ X ∈ p.localList t, p.trial X) =
    ((d:ℝ)-1)^l * ∏ i, transferK w (t i) (t (i+1)) := by
  have he (X) (hX : X ∈ p.localList t) :
      p.trial X = cost (m:=m) (w:=w) t := by rw [trial,p.local_palette hX]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,localList,Fintype.card_piFinset,Nat.cast_prod,cost,
    ← prod_mul_distrib]
  have hg (i : ZMod l) : ((p.localSet (t i) (t (i+1))).card:ℝ) * ((m*(w (t i):ℝ))^2)⁻¹ =
      ((d:ℝ)-1) * transferK w (t i) (t (i+1)) := by
    have := p.hm
    have := p.hw (t i)
    rw [p.local_card]
    field_simp
  rw [prod_congr rfl (fun i _ => hg i),prod_mul_distrib,prod_const,card_univ,ZMod.card]

theorem try_total (l : ℕ) [NeZero l] :
    ∑ X ∈ p.tries l, p.trial X = traceMass d k (Fintype.card C) l := by
  rw [← Finset.sum_fiberwise (p.tries l) p.palette p.trial]
  simp_rw [p.try_fiber,p.local_total]
  rw [← mul_sum,traceMass,← color_trace p.total l,circular]

omit [Fintype C] in
theorem trial_nn (X : Rep n d m k l) : 0 ≤ p.trial X := prod_nonneg fun _ _ => by positivity

omit [Fintype C] in
theorem trial_le (X : Rep n d m k l) : p.trial X ≤ ((m:ℝ)^(2*l))⁻¹ := by
  have he : ((m:ℝ)^(2*l))⁻¹ = ∏ _ : ZMod l, ((m:ℝ)^2)⁻¹ := by
    rw [prod_const,card_univ,ZMod.card,pow_mul,inv_pow]
  rw [he,trial,cost]
  refine prod_le_prod₀ (fun _ _ => by positivity) ?_
  intro i _
  have := p.hm
  have hu : (1:ℝ) ≤ w (p.palette X i) := by exact_mod_cast p.hw _
  exact (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity)
    (le_mul_of_one_le_right (by positivity) hu) _))

end Paint
end
end Occupy
