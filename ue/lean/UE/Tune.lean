module
public import UE.Light

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k n m l j T : ℕ}
  {a b c t r p s ε δ γ : ℝ} {S : Finset V} {x y : Table V m k}

theorem tune (hk : 0 < k) (hb : b ∈ Set.Icc (0:ℝ) 1) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (ht : 0 < t) (he : 0 < ε) :
    ∃ d : Market k, d.b = b ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      ∀ {m : ℕ}, (m:ℝ) ≤ a*Fintype.card V → ∀ {R : UE.Dist (Row V k)},
      Light R c → chance (iid R m) (fun x => t*Fintype.card V < d.regret x) ≤ ε := by
  let L := sizeBudget k a c
  have hn : 0 ≤ L := by unfold L sizeBudget; positivity
  let g := ε*t/(1+L)
  have hg : 0 < g := by unfold g; positivity
  have hg' : g*L ≤ ε*t := by
    have hh : g*(1+L) = ε*t := div_mul_cancel₀ _ (by positivity)
    linarith only [hh,hg]
  obtain ⟨T,hT⟩ := exists_nat_gt (1/(ε*t*g))
  have hT' : (0:ℝ) < T := lt_of_le_of_lt (by positivity) hT
  let d : Market k := ⟨hk,b,hb,g,hg,T,by exact_mod_cast hT'⟩
  have hs : 1 + (T:ℝ)*g^2*L ≤ ε*t*(2*g*T) := by
    linarith only [(div_lt_iff₀ (by positivity)).mp hT,
      mul_le_mul_of_nonneg_left hg' (show 0 ≤ (T:ℝ)*g by positivity)]
  refine ⟨d,rfl,?_⟩
  intro V _ _ _ m hm R hl
  have hp : 0 < t*Fintype.card V := by positivity
  refine le_trans (markov _ (f := d.regret) d.regret_nn hp (fun _ hx => hx.le)) ?_
  rw [div_le_iff₀ hp,← mul_assoc]
  exact d.mean_regret hl ha hm hs

variable {A M : Type} [Fintype A] [Fintype M] [Nonempty A] [DecidableEq A]

theorem budget_choice (W : Rules A M k) (hk : 2 ≤ k) (hc : Safe k c)
    (h0 : 0 ≤ a) (ha : a < c) (ht : 0 < t) :
    ∃ b ∈ Set.Ioo (0:ℝ) 1, ∃ δ > 0, ∀ ε > 0,
    ∃ d : Market k, d.b = b ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      Fintype.card V = n → ∀ {m : ℕ}, (m:ℝ) ≤ a*n →
      ∀ R, Near W δ (V := V) R → chance (iid R m) (fun x => (1-b)*t*n < d.bill x) ≤ ε := by
  obtain ⟨b,hb,u,hu,hen⟩ := low_hall W hk hc h0 ha (show 0 < t/4 by positivity)
  have hk' : 0 < k := by omega
  have ht' := half_pos (mul_pos (sub_pos.mpr hb.2) ht)
  refine ⟨b,hb,min u (tiny A k),lt_min hu (tiny_pos A hk'),?_⟩
  intro ε he
  obtain ⟨d,hd,hd'⟩ := tune hk' (Set.Ioo_subset_Icc_self hb) h0
    (show (0:ℝ) ≤ 2*Fintype.card A*k by positivity) ht' (half_pos he)
  refine ⟨d,hd,?_⟩
  filter_upwards [hen,hall_uniform ht' (half_pos he)] with n hn hv
  intro V _ _ _ hn' m hm R hR
  have hm' : m ≤ n := by
    exact_mod_cast hm.trans (mul_le_of_le_one_left (by positivity) (ha.trans hc.1).le)
  have hs := hv hm' R b (le_trans (hn hn' hm R (hR.shrink (min_le_left ..))) (by apply le_of_eq;ring))
  have hw := hd' (V := V) (m := m) (hn'.symm ▸ hm)
    ((hR.shrink (min_le_right ..)).light hk')
  rw [hn'] at hw
  refine le_trans (chance_mono _ ?_) ((chance_pair _ _ _).trans
    ((add_le_add hs hw).trans_eq (add_halves ε)))
  intro x hx
  by_contra! h
  have hh := d.bill_le_hall x
  rw [hd] at hh
  linarith only [hx,h.1,h.2,hh]

end
end UE

