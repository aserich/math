module
public import UE.MarkedGraph
public import UE.Statement

@[expose] public section
namespace UE.Partial
open Real Finset Filter Topology
noncomputable section
variable {k n m l j : ℕ} {a c b p s y z ε δ : ℝ}
open scoped Classical
variable {A M V : Type} [Fintype A] [Fintype M] [Fintype V] [DecidableEq V]
  {W : Rules A M k} {t : ℝ}


/-- Simultaneous probability bound in the three models. For a law invariant
under slot permutations, the simple case includes all orders fixed before
drawing the marks. -/
def models (W : Rules A M k) (n m : ℕ) (H : Finset (Fin n → A) → Prop) (δ : ℝ) :=
  (∀ [NeZero n], ∀ mode, chance (law W mode (Fin n) m) (fun X => H (solutionSet W X)) ≤ δ) ∧
  (m ≤ n.choose k → allOrders W H m δ)

theorem models.mono {H G : Finset (Fin n → A) → Prop} (ht : models W n m H δ)
    (h : ∀ D, G D → H D) : models W n m G δ := by
  constructor
  · intro hn mode
    exact (chance_mono _ (fun X => h (solutionSet W X))).trans (ht.1 mode)
  intro hm
  apply all_orders
  refine le_trans ?_ (ht.2 hm).1
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro g _
  apply Dist.mono
  intro i
  exact chance_mono _ fun _ => h _

theorem uniform_invariant (q k : ℕ) [NeZero q] :
    Invariant (forget (entire q k)) := by
  intro g f
  change (uniformLaw (Catalogue q k)).E
    (fun s => f (fun u => (entire q k).test s (u ∘ g))) = _
  have hx (s : Catalogue q k) :
      (fun u => (entire q k).test s (u ∘ g)) = (entire q k).test (turn g s) :=
    funext fun _ => propext (turn_test _ _ _).symm
  simp_rw [hx]
  exact Dist.uniform_comp (turn g) (fun i => f ((entire q k).test i))

variable [DecidableEq A] [Nonempty A]

theorem lower_all (W : UE.Rules A M k) (hk : 3 ≤ k)
    (hz : 0 < z) (he : truncMean z = k) (h0 : 0 ≤ a) (ha : a < density k z)
    (l : ℕ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m:ℝ) ≤ a*n →
      models (forget W) n m (lowerEvent n m l ε) δ := by
  filter_upwards [inspect_low W hk hz he h0 ha l hε hδ,simple_low W hk hz he h0 ha l hε hδ,
    eventually_ge_atTop k] with n hi hs hn
  intro m hm
  refine ⟨?_,fun _ => (hs m hm).2⟩
  intro _ mode
  have hh := hi m hm
  cases mode with
  | replacement =>
    have h := hh False
    rw [finite_event _ _ hn,style,ite_eq_right (show ¬False from id)] at h
    exact h
  | distinct =>
    have h := hh True
    rw [finite_event _ _ hn,style,ite_eq_left trivial] at h
    exact h

theorem upper_all (W : Rules A M k) (hk : 3 ≤ k) (hz : 0 < z) (he : truncMean z = k)
    (hy : z < y) (h0 : 0 < p) (hp : p < survival y) (ht : 0 < t) (hδ : 0 < δ) :
    ∃ c ∈ Set.Ioo (density k z) (density k y), ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      c*n ≤ (m:ℝ) → models W n m (fails W p t) δ := by
  obtain ⟨b,hb,hb'⟩ := high_threshold W hk hz he hy h0 hp ht hδ
  obtain ⟨d,hd,hd'⟩ := simple_high W hk hz he hy h0 hp ht hδ
  refine ⟨max b d,⟨hb.1.trans_le (le_max_left ..),max_lt hb.2 hd.2⟩,?_⟩
  filter_upwards [hb',hd'] with n hlo hhi
  intro m hm
  have hmb := (mul_le_mul_of_nonneg_right (le_max_left b d) (Nat.cast_nonneg (α := ℝ) n)).trans hm
  have hmd := (mul_le_mul_of_nonneg_right (le_max_right b d) (Nat.cast_nonneg (α := ℝ) n)).trans hm
  refine ⟨?_,hhi m hmd⟩
  intro _ mode
  refine (chance_mono _ ?_).trans (hlo (Fintype.card_fin n) hmb mode)
  intro X hx h
  rw [rigid,Fintype.card_fin] at h
  obtain ⟨S,hS,hf⟩ := h
  refine hx ⟨S,hS,?_⟩
  intro v hV
  have hu := hf v (mem_filter.mp hV).2
  rw [closeTo,Fintype.card_fin] at hu
  exact hu

/-- The opening theorem, with a single cutoff for the three sampling rules. -/
theorem threshold (W : UE.Rules A M k) (hk : 3 ≤ k)
    (hz : 0 < z) (he : truncMean z = k) (hc : ¬∃ v, W.common v)
    (ha : 0 ≤ a) (hl : a < density k z) (hu : density k z < b) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      ((m:ℝ) ≤ a*n → models (forget W) n m (fun D => ¬D.Nonempty) δ) ∧
      (b*n ≤ (m:ℝ) → models (forget W) n m Finset.Nonempty δ) := by
  obtain ⟨y,⟨hy,hb⟩,_⟩ := upper_exists hk hz he hu
  obtain ⟨p,hp,hp'⟩ := exists_between (surv (hz.trans hy)).1
  obtain ⟨r,hr,ht⟩ := upper_all (forget W) hk hz he hy hp hp' zero_lt_one hd
  filter_upwards [lower_all W hk hz he ha hl 0 zero_lt_one hd,ht] with n h hn
  intro m
  constructor
  · exact fun hm => (h m hm).mono fun _ h0 h1 => h0 h1.1
  intro hm
  have hmb := (mul_le_mul_of_nonneg_right (hr.2.le.trans_eq hb)
    (Nat.cast_nonneg (α := ℝ) n)).trans hm
  refine (hn m hmb).mono ?_
  rintro D ⟨v,hv⟩ ⟨S,_,hS⟩
  obtain ⟨u,hu,_⟩ := hS v hv
  exact hc ⟨u,hu⟩

theorem uniform_threshold {q : ℕ} [NeZero q] (hq : 2 ≤ q) (hk : 3 ≤ k)
    (hz : 0 < z) (he : truncMean z = k)
    (ha : 0 ≤ a) (hl : a < density k z) (hu : density k z < b) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      ((m:ℝ) ≤ a*n → models (forget (entire q k)) n m (fun D => ¬D.Nonempty) δ) ∧
      (b*n ≤ (m:ℝ) → models (forget (entire q k)) n m Finset.Nonempty δ) :=
  threshold _ hk hz he (no_constant hq k) ha hl hu hd

end
end UE.Partial
