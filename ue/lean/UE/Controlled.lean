module
public import UE.Truncated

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

theorem type_slack (A : Type) [Fintype A] :
    ∃ t ∈ Set.Ioc (0:ℝ) 1, Fintype.card A * t ≤ 1/8 ∧
      ∃ s > 0, s*log (Fintype.card A) ≤ t^2/8 := by
  let q := Fintype.card A
  let t := (1:ℝ)/8/(q+1)
  have ht : 0 < t := by unfold t; positivity
  have he : t*(q+1) = 1/8 := div_mul_cancel₀ _ (by positivity)
  have hq : 0 ≤ t*q := by positivity
  have hl := log_natCast_nonneg q
  refine ⟨t,⟨ht,by linarith only [he,hq]⟩,?_,t^2/8/(log q+1),by positivity,?_⟩
  · change q*t ≤ _
    linarith only [he,ht]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (by positivity : 0 ≤ t^2/8/(log q+1))).trans_eq (div_mul_cancel₀ _ (by positivity))

theorem risk_control (W : Rules A M k) (hk : 3 ≤ k) (hc : Safe k c)
    (h0 : 0 ≤ a) (ha : a < c) (hr : 0 < r) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      Fintype.card V = n → ∀ {m : ℕ}, (m:ℝ) ≤ a*n →
      chance (game W V m) (fun X => r < risk W X) ≤ ε := by
  let e := min 1 (min (ε/2) (ε/2*r/11))
  have he' : 0 < e := lt_min zero_lt_one (lt_min (half_pos he) (by positivity))
  have hε : e+11*e/r ≤ ε := by
    have hu : e ≤ ε/2*r/11 := (min_le_right ..).trans (min_le_right ..)
    have hv : e ≤ ε/2 := (min_le_right ..).trans (min_le_left ..)
    linarith only [hv, (div_le_iff₀ hr).mpr (show 11*e ≤ ε/2*r by linarith only [hu])]
  obtain ⟨t,ht,hq,s,hs,hb⟩ := type_slack (A × A)
  obtain ⟨b,hb',δ,hδ,hi⟩ := budget_choice W (by omega) hc h0 ha hs
  obtain ⟨d,hd,hen⟩ := hi e he'
  have hd' : d.b < 1 := hd.trans_lt hb'.2
  filter_upwards [hen,first_estimate W hk hδ he' (show e ≤ 1 from min_le_left ..),
    central_estimate W.pair hk he',middle_estimate W.pair hk ht.2 hq he',
    far_estimate W.pair d hd' ht.1 hb he'] with n hn h1 h2 h3 h4
  intro V _ _ _ hv m hm
  have hl : m ≤ n := by
    exact_mod_cast hm.trans (mul_le_of_le_one_left (by positivity) (ha.trans hc.1).le)
  have hg (R : UE.Dist (Row V k)) (h : Near W δ R) :
      chance (iid R m) (fun x => ¬insideBudget d s x) ≤ e := by
    simpa only [insideBudget,not_not,hv,hd] using hn hv hm R h
  have hu := h1 hv hl (insideBudget d s) hg
  have hc' := h2 hv hl
  have hm' := h3 hv hl
  have hf := h4 hv hl
  rw [← hv] at hc' hm'
  have hh := risk_estimate (t := t) W (insideBudget d s) hu hc' hm' hf
  exact (risk_probability W _ (hg _ (Or.inl rfl)) hh hr).trans hε

end
end UE

