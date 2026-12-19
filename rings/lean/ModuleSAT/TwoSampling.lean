module
public import ModuleSAT.TwoPotential

@[expose] public section
namespace ModuleSAT.TwoForm
open Filter Topology
noncomputable section

variable {F G : Type} [AddCommGroup F] [AddCommGroup G] [Fintype F] [Fintype G]
  {L : Type} [Fintype L] {ρ : ℝ}

def byCoin (a : Bool → G →+ F) (hr : ρ ∈ Set.Icc (0:ℝ) 1) (Q : Dist L) (g : L → F)
    (k n : ℕ) [NeZero n] (m : ℕ) :=
  let row := given ((iid (toss hr) k).prod (iid (Dist.uniform (Fin n)) k))
    (fun r => Function.Injective r.2)
  (iid row m).E fun Z => chance (iid Q m) fun b =>
    ∃ x : Fin n → G, ∀ e, ∑ i, a ((Z e).1 i) (x ((Z e).2 i)) = g (b e)

theorem coin_sample (a : Bool → G →+ F) (hr : ρ ∈ Set.Icc (0:ℝ) 1) (Q : Dist L) (g : L → F)
    (k n : ℕ) [NeZero n] (m : ℕ) :
    satProb ((toss hr).image a) (Q.image g) k n m = byCoin a hr Q g k n m := by
  let f : (Config Bool k × Config (Fin n) k) → Row G F k n :=
    fun r => (a ∘ r.1,r.2)
  have he : ((iid (toss hr) k).prod (iid (Dist.uniform (Fin n)) k)).image f =
      (iid ((toss hr).image a) k).prod (iid (Dist.uniform (Fin n)) k) := by
    apply Dist.ext_E
    intro w
    rw [Dist.image_E,Dist.prod_E,Dist.prod_E,← iid_map]
  rw [← Statement.probability_eq]
  unfold Statement.probability Statement.sampleLaw
  rw [← he,← FiniteRing.map_given,← iid_map]
  apply Dist.eq
  intro Z
  rw [chance,← iid_map]
  rfl

theorem scalar.transition [Nontrivial F] (h : scalar F) (hr : ρ ∈ Set.Icc (0:ℝ) 1)
    {q : Dist F} (hq : varied q) {k : ℕ} (hk : 3 ≤ k) :
    0 < cutoff k ρ ∧ atIncidence (pair F hr) q k (cutoff k ρ) := by
  have hc := hq.nonzero (pair F hr) k
  rw [h.formula hr hq hk]
  exact fixed_margin hk hc ((critical_positive hc hk).mpr ((pair_onto hr).linear q k))

end
end ModuleSAT.TwoForm
