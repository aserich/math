module
public import UE.SamplingMode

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

theorem low_threshold (W : Rules A M k) (hk : 3 ≤ k)
    {z : ℝ} (hz : 0 < z) (he : truncMean z = k)
    (h0 : 0 ≤ a) (ha : a < density k z)
    (l : ℕ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      Fintype.card V = n → ∀ {m : ℕ}, (m:ℝ) ≤ a*n → ∀ mode,
      chance (law W mode V m) (fun X => ¬successful W X l ε) ≤ δ := by
  filter_upwards [large_enough k,satisfactory W hk (root_safe (by omega) hz he)
    h0 ha l hε (mul_pos (exp_pos (-(2*a*k^2))) hδ)] with n hn hh
  intro V _ _ _ hv m hm mode
  subst n
  exact transfer W _ mode h0 hn hm (hh rfl hm)

theorem high_threshold (W : Rules A M k) (hk : 3 ≤ k)
    {y z : ℝ} (hz : 0 < z) (he : truncMean z = k) (hy : z < y)
    (h0 : 0 < p) (hp : p < survival y) (ht : 0 < t) (hδ : 0 < δ) :
    ∃ c < density k y, ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      Fintype.card V = n → ∀ {m : ℕ}, c*n ≤ (m:ℝ) → ∀ mode,
      chance (law W mode V m) (fun X => ¬rigid W p t X) ≤ δ := by
  let a := density k y
  have ha : 0 < a := density_pos (by omega) (hz.trans hy)
  obtain ⟨b,hb,hen⟩ := rigidity W hk hz he hy h0 hp ht (mul_pos (exp_pos (-(2*a*k^2))) hδ)
  obtain ⟨c,hc,hc'⟩ := exists_between (max_lt hb ha)
  have hc0 := (le_max_right ..).trans_lt hc
  refine ⟨c,hc',?_⟩
  filter_upwards [hen,large_enough k,(atRate_law hc0.le).lower ((le_max_left ..).trans_lt hc)]
    with n hn hl hu
  intro V _ _ _ hv m hm mode
  subst n
  have hle : atRate c (Fintype.card V) ≤ m := by exact_mod_cast (atRate_le hc0.le _).trans hm
  have hq : (atRate c (Fintype.card V):ℝ) ≤ a*Fintype.card V :=
    (atRate_le hc0.le _).trans (mul_le_mul_of_nonneg_right hc'.le (by positivity))
  exact (rigid_mono W mode V p t hle).trans (transfer W _ mode ha.le hl hq (hn rfl hu))

theorem unsolvable (W : Rules A M k) (hk : 3 ≤ k)
    {z : ℝ} (hz : 0 < z) (he : truncMean z = k)
    (ha : density k z < a) (hc : ¬∃ c, W.common c) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      Fintype.card V = n → ∀ {m : ℕ}, a*n ≤ (m:ℝ) → ∀ mode,
      chance (law W mode V m) (fun X => ∃ u, solves W X u) ≤ δ := by
  obtain ⟨y,⟨hy,ha'⟩,_⟩ := upper_exists hk hz he ha
  have hp := (surv (hz.trans hy)).1
  obtain ⟨c,hc',hen⟩ := high_threshold W hk hz he hy (half_pos hp) (half_lt_self hp) zero_lt_one hδ
  filter_upwards [hen] with n hn
  intro V _ _ _ hv m hm mode
  have ht := (mul_le_mul_of_nonneg_right (hc'.trans_eq ha').le
    (Nat.cast_nonneg (α := ℝ) n)).trans hm
  refine le_trans (chance_mono _ ?_) (hn hv ht mode)
  rintro X ⟨u,hu⟩ ⟨S,_,hs⟩
  obtain ⟨v,hv,_⟩ := hs u hu
  exact hc ⟨v,hv⟩

end
end UE

