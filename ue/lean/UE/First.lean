module
public import UE.Typical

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

omit [DecidableEq A] in
theorem slice_first (W : Rules A M k) (G : Table V m k → Prop) (h0 : 0 ≤ ε)
    (h1 : ε ≤ 1) (hF : chance (uniformLaw (V → A)) (fun z => t < skew z) ≤ ε)
    (hB : ∀ z : V → A, skew z ≤ t → 1-ε ≤ bias W m z)
    (hG : ∀ z : V → A, skew z ≤ t → chance (iid (planted W z) m) (fun x => ¬G x) ≤ ε) :
    1-3*ε ≤ (game W V m).E (paid W G) := by
  let U := uniformLaw (V → A)
  have he (z : V → A) :
      1-2*ε - mask (t < skew z) ≤
        mask True * (bias W m z * chance (iid (planted W z) m) G) := by
    rw [keep trivial,one_mul]
    by_cases h : t < skew z
    · rw [keep h]
      exact le_trans (by linarith only [h0]) (mul_nonneg (bias_nn ..) (chance_nn ..))
    rw [drop h,sub_zero]
    have hh := hG z (le_of_not_gt h)
    rw [chance_not] at hh
    have hc : 1-ε ≤ chance (iid (planted W z) m) G := by linarith only [hh]
    have hm := mul_le_mul (hB z (le_of_not_gt h)) hc (sub_nonneg.mpr h1) (bias_nn ..)
    linarith only [hm,sq_nonneg ε]
  have hl := U.mono he
  rw [← slice_moment W G (fun _ => True),Dist.sub,Dist.const] at hl
  simp only [slice_true] at hl
  refine le_trans ?_ hl
  unfold chance at hF
  unfold U
  linarith only [hF]

theorem first_estimate (W : Rules A M k) (hk : 3 ≤ k)
    (hδ : 0 < δ) (he : 0 < ε) (he' : ε ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      Fintype.card V = n → ∀ {m}, m ≤ n → ∀ G : Table V m k → Prop,
      (∀ R, Near W δ R → chance (iid R m) (fun x => ¬G x) ≤ ε) →
      1-3*ε ≤ (game W V m).E (paid W G) := by
  filter_upwards [near_bias W hk he,typical A he,radius_lim.eventually (ge_mem_nhds hδ)]
    with n hb hu hr
  intro V _ _ _ hn m hm G hg
  exact slice_first W G he.le he' (hu hn) (fun z hz => (hb hn hm z hz).1)
    (fun z hz => hg _ (Or.inr ⟨z,hz.trans hr,rfl⟩))

omit [DecidableEq A] in
theorem central_estimate (W : Rules A M k) (hk : 3 ≤ k) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      Fintype.card V = n → ∀ {m}, m ≤ n →
      (game W V m).E (sliceCount W (fun z => skew z ≤ radius n)) ≤ 1+ε := by
  filter_upwards [near_bias W hk he] with n hh
  intro V _ _ _ hn m hm
  rw [slice_full]
  refine le_trans (Dist.mono _ ?_) (le_of_eq (Dist.const _ _))
  intro z
  by_cases hz : skew z ≤ radius n
  · rw [keep hz,one_mul]
    exact (hh hn hm _ hz).2
  rw [drop hz,zero_mul]
  positivity

end
end UE

