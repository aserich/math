module
public import UE.Readout
public import UE.UniformRows

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {A M V : Type} [Fintype A] [Fintype M] [Fintype V] {k n m l j : ℕ}
  {a b c t r p s ε δ : ℝ} {P Q : UE.Dist A} {f g : A → ℝ}
variable {W : Rules A M k}
variable [DecidableEq A] [Nonempty V] {z : V → A}
variable [DecidableEq V] [Nonempty A]
variable {S : Finset V} {x : Table V m k}
variable {d : Market k} {Y : Sample V M m k}

open scoped Classical

def event (W : Rules A M k) (d : Prop) (n m : ℕ) (H : Finset (Fin n → A) → Prop) : ℝ :=
  ∑ X ∈ univ.filter (fun X : Sample (Fin n) M m k => H (pool W X)), ∏ i,
    (if X.1 i ∈ allowed d (Fin n) k then ((allowed d (Fin n) k).card:ℝ)⁻¹ else 0) * W.law (X.2 i)

omit [Nonempty A] [DecidableEq A] in
theorem finite_event (W : Rules A M k) (d : Prop) (hk : k ≤ n) [NeZero n]
    (H : Finset (Fin n → A) → Prop) :
    event W d n m H = chance (law W (style d) (Fin n) m) (fun X => H (pool W X)) :=
  (finite_probability W d (by simpa) _).symm

def flatness {n : ℕ} (D : Finset (Fin n → A)) (l : ℕ) :=
  (∑ I : Fin l → Fin n, (∑ v : Fin l → A,
    |((D.filter (fun z => z ∘ I = v)).card:ℝ) / D.card - ((Fintype.card A:ℝ)^l)⁻¹|) / 2) /
      (n:ℝ)^l

def lowerEvent (n m l : ℕ) (ε : ℝ) (D : Finset (Fin n → A)) :=
  ¬(D.Nonempty ∧ |(D.card:ℝ) * (Fintype.card A:ℝ)^m / (Fintype.card A:ℝ)^n - 1| ≤ ε ∧
     flatness D l ≤ ε)

def upperEvent (W : Rules A M k) (p t : ℝ) (D : Finset (Fin n → A)) :=
  ¬∃ S : Finset (Fin n), p * n ≤ (S.card:ℝ) ∧ ∀ z ∈ D, ∃ a : A,
    W.common a ∧ (S.card:ℝ) ≤ (S.filter (fun i => z i = a)).card + t * n

theorem inspect_low (W : Rules A M k) (hk : 3 ≤ k)
    {z : ℝ} (hz : 0 < z) (he : truncMean z = k)
    (h0 : 0 ≤ a) (ha : a < density k z)
    (l : ℕ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m:ℝ) ≤ a*n → ∀ d,
      event W d n m (lowerEvent n m l ε) ≤ δ := by
  filter_upwards [low_threshold W hk hz he h0 ha l hε hδ,eventually_ge_atTop k] with n hh hn
  have : NeZero n := ⟨by omega⟩
  intro m hm d
  rw [finite_event _ _ hn]
  refine le_trans (chance_mono _ ?_) (hh (Fintype.card_fin n) hm (style d))
  intro X hx h
  obtain ⟨hp,hr,hl⟩ := h
  rw [finite_error hp,distanceToFlat,Fintype.card_fin] at hl
  rw [normalized_eq,Fintype.card_fin] at hr
  rw [pool_size,Nat.cast_pos,card_pos] at hp
  exact hx ⟨hp,hr,hl⟩

theorem inspect_high (W : Rules A M k) (hk : 3 ≤ k)
    {y z : ℝ} (hz : 0 < z) (he : truncMean z = k) (hy : z < y)
    (h0 : 0 < p) (hp : p < survival y) (ht : 0 < t) (hδ : 0 < δ) :
    ∃ c < density k y, ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, c*n ≤ (m:ℝ) → ∀ d,
      event W d n m (upperEvent W p t) ≤ δ := by
  obtain ⟨c,hc,hen⟩ := high_threshold W hk hz he hy h0 hp ht hδ
  refine ⟨c,hc,?_⟩
  filter_upwards [hen,eventually_ge_atTop k] with n hh hn
  have : NeZero n := ⟨by omega⟩
  intro m hm d
  rw [finite_event _ _ hn]
  refine le_trans (chance_mono _ ?_) (hh (Fintype.card_fin n) hm (style d))
  intro X hx h
  rw [rigid,Fintype.card_fin] at h
  obtain ⟨S,hS,hs⟩ := h
  refine hx ⟨S,hS,?_⟩
  intro z hz
  have hu := hs z (mem_filter.mp hz).2
  rw [closeTo,Fintype.card_fin] at hu
  exact hu

end
end UE

