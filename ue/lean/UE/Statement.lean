module
public import UE.Inspection

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section

namespace Statement
open scoped Classical
variable {A M : Type} [Fintype A] [Fintype M] [DecidableEq A] [Nonempty A] {k n m : ℕ}

def g (k : ℕ) (z : ℝ) := z / (k * (1 - exp (-z))^(k-1))

theorem location (hk : 3 ≤ k) :
    (∃! z : ℝ, 0 < z ∧ z*(exp z-1)/(exp z-1-z) = k) ∧
    ∀ z : ℝ, 0 < z → z*(exp z-1)/(exp z-1-z) = k →
      0 < g k z ∧ g k z < 1 ∧ ∀ a > g k z, ∃! y, z < y ∧ g k y = a :=
  ⟨root_exists hk,fun _ hz he => ⟨density_pos (by omega) hz,
    (root_safe (by omega) hz he).1,fun _ => upper_exists hk hz he⟩⟩

abbrev Instance (M : Type) (n m k : ℕ) := (Fin m → Fin k → Fin n) × (Fin m → M)

def solutions (R : M → (Fin k → A) → Prop) (X : Instance M n m k) :=
  univ.filter (fun z : Fin n → A => ∀ i, R (X.2 i) (z ∘ X.1 i))

/-- If d holds, each ordered row has distinct entries. Otherwise every row is allowed. -/
def probability (weight : M → ℝ) (R : M → (Fin k → A) → Prop) (d : Prop) (n m : ℕ)
    (H : Finset (Fin n → A) → Prop) :=
  let U := univ.filter (fun u : Fin k → Fin n => d → Function.Injective u)
  ∑ X ∈ univ.filter (fun X : Instance M n m k => H (solutions R X)), ∏ i,
    (if X.1 i ∈ U then (U.card:ℝ)⁻¹ else 0) * weight (X.2 i)

/-- Total variation averaged over ordered lists of l uniform locations. -/
def averageTV (D : Finset (Fin n → A)) (l : ℕ) :=
  (∑ I : Fin l → Fin n, (∑ v : Fin l → A,
    |((D.filter (fun z => z ∘ I = v)).card:ℝ) / D.card - ((Fintype.card A:ℝ)^l)⁻¹|) / 2) /
      (n:ℝ)^l

omit [Nonempty A] [DecidableEq A] in
theorem read_event (W : Rules A M k) (d : Prop) (n m : ℕ) (H : Finset (Fin n → A) → Prop) :
    event W d n m H = probability W.law W.test d n m H := by
  have he (X : Instance M n m k) : pool W X = solutions W.test X := by
    ext x
    simp only [pool,solutions,mem_filter,solves]
  have hu : allowed d (Fin n) k =
      univ.filter (fun u : Fin k → Fin n => d → Function.Injective u) := by
    ext x
    simp [allowed]
  simp only [event,he,probability,hu]

theorem universal (hk : 3 ≤ k) (weight : M → ℝ) (hn : ∀ i, 0 ≤ weight i) (hs : ∑ i, weight i = 1)
    (R : M → (Fin k → A) → Prop)
    (hu : ∀ i j x, ∃! a, R i (Function.update x j a))
    {z : ℝ} (hz : 0 < z) (he : z*(exp z-1)/(exp z-1-z) = k)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    (∀ a : ℝ, 0 ≤ a → a < g k z → ∀ l : ℕ,
      ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m:ℝ) ≤ a*n → ∀ d,
        probability weight R d n m (fun D => ¬(D.Nonempty ∧
          |(D.card:ℝ)*(Fintype.card A:ℝ)^m/(Fintype.card A:ℝ)^n - 1| ≤ ε ∧
          averageTV D l ≤ ε)) ≤ δ) ∧
    (∀ y > z, ∀ p : ℝ, 0 < p → p < 1 - exp (-y) →
      ∃ c < g k y, ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, c*n ≤ (m:ℝ) → ∀ d,
        probability weight R d n m (fun D => ¬∃ S : Finset (Fin n), p*n ≤ (S.card:ℝ) ∧
          ∀ x ∈ D, ∃ a : A, (∀ i, 0 < weight i → R i (fun _ => a)) ∧
          (S.card:ℝ) ≤ (S.filter (fun j => x j = a)).card + ε*n) ≤ δ) := by
  let W : Rules A M k := ⟨⟨weight,hn,hs⟩,R,hu⟩
  constructor
  · intro a h0 ha l
    have h := inspect_low W hk hz he h0 ha l hε hδ
    simp only [read_event] at h
    exact h
  · intro y hy p hp hp'
    have h := inspect_high W hk hz he hy hp hp' hε hδ
    simp only [read_event] at h
    exact h

/-- Above the threshold, any common constant guarantees nonemptiness but
    prevents local uniformity already on ordered pairs of random locations. -/
theorem broken_symmetry (hk : 3 ≤ k) (weight : M → ℝ) (hn : ∀ i, 0 ≤ weight i)
    (hs : ∑ i, weight i = 1) (R : M → (Fin k → A) → Prop)
    (hu : ∀ i j x, ∃! a, R i (Function.update x j a))
    (hc : ∃ c : A, ∀ i, 0 < weight i → R i (fun _ => c)) (hq : 2 ≤ Fintype.card A)
    {z a δ : ℝ} (hz : 0 < z) (he : z*(exp z-1)/(exp z-1-z) = k)
    (ha : g k z < a) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, a*n ≤ (m:ℝ) → ∀ d,
      probability weight R d n m
        (fun D => ¬(D.Nonempty ∧ 1/32 ≤ averageTV D 2)) ≤ δ := by
  let W : Rules A M k := ⟨⟨weight,hn,hs⟩,R,hu⟩
  filter_upwards [UE.broken_symmetry W hk hz he ha hc hq hδ,eventually_ge_atTop k] with n hh hn'
  have : NeZero n := ⟨by omega⟩
  intro m hm d
  change probability W.law W.test d n m _ ≤ δ
  rw [← read_event,finite_event _ _ hn']
  refine le_trans (chance_mono _ ?_) (hh (Fintype.card_fin n) hm (style d))
  intro X hx h
  obtain ⟨hp,_,hl⟩ := h
  rw [finite_error hp,distanceToFlat,Fintype.card_fin] at hl
  rw [pool_size,Nat.cast_pos,card_pos] at hp
  exact hx ⟨hp,hl⟩

end Statement
end
end UE
