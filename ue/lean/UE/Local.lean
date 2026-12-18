module
public import UE.Collision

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

omit [DecidableEq A] [Nonempty V] in
theorem answer_collision (W : Rules A M k) (X : Sample V M m k) (I : Config V l) :
    collision (answers W X I) =
    (solutionLaw W X).E (fun z => (solutionLaw W X).E fun w => mask (z ∘ I = w ∘ I)) := by
  simp only [collision,answers,Dist.image_E]

theorem local_square (W : Rules A M k) (X : Sample V M m k) (l : ℕ) :
    localError W X l ^ 2 ≤ Fintype.card (Config A l) *
      (l*radius (Fintype.card V) + exceptional W X) := by
  let L := iid (uniformLaw V) l
  let U := solutionLaw W X
  have hh : L.E (fun I => collision (answers W X I)) ≤ (Fintype.card (Config A l):ℝ)⁻¹ +
      l*radius (Fintype.card V) + exceptional W X := by
    simp_rw [answer_collision]
    rw [L.swap]
    have hi (z : V → A) : L.E (fun I => U.E fun w => mask (z ∘ I = w ∘ I)) ≤
        (Fintype.card (Config A l):ℝ)⁻¹ + l*radius (Fintype.card V) +
        U.E (fun w => mask (radius (Fintype.card V) < skew (couple z w))) := by
      rw [L.swap]
      simpa only [L,agreement_power,Dist.add,Dist.const] using
        U.mono (fun w => (agreement_power z w l).le.trans (agreement_bound z w l))
    have he := U.mono hi
    rw [Dist.add U,Dist.const] at he
    exact he
  refine (L.jensen_sq (fun I => diff (answers W X I) (uniformLaw (Config A l))/2)).trans
    ((L.mono (fun I => collision_diff (answers W X I))).trans ?_)
  rw [Dist.left,Dist.sub,Dist.const]
  exact mul_le_mul_of_nonneg_left (by linarith only [hh]) (by positivity)

def successful (W : Rules A M k) (X : Sample V M m k) (l : ℕ) (ε : ℝ) :=
  0 < found W X ∧ |normalized W X - 1| ≤ ε ∧ localError W X l ≤ ε

theorem success_of_risk (hr : risk W Y ≤ r) (hr' : r ≤ 1/8) (hs : r ≤ ε^2)
    (he : 0 < ε) (hl : Fintype.card (Config A l)*(l*radius (Fintype.card V)+4*r) ≤ ε^2) :
    successful W Y l ε := by
  obtain ⟨hu,hv,hw⟩ := risk_read hr hr'
  have hg := hu.trans ((sqrt_le_sqrt hs).trans_eq (sqrt_sq he.le))
  have hh := local_square W Y l
  have hi := hh.trans ((mul_le_mul_of_nonneg_left (add_le_add_right hw _)
    (by positivity)).trans hl)
  exact ⟨hv,hg,le_of_sq_le_sq hi he.le⟩

theorem satisfactory (W : Rules A M k) (hk : 3 ≤ k)
    (hc : Safe k c) (h0 : 0 ≤ a) (ha : a < c)
    (l : ℕ) (he : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      Fintype.card V = n → ∀ {m : ℕ}, (m:ℝ) ≤ a*n →
      chance (game W V m) (fun X => ¬successful W X l ε) ≤ δ := by
  let q := (Fintype.card (Config A l):ℝ)
  let r := min (1/8) (min (ε^2) (ε^2/8/q))
  have hq : 0 < q := by unfold q;positivity
  have hr : 0 < r := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hl : q * (4*r) < ε^2 := by
    have hu : r ≤ ε^2/8/q := (min_le_right ..).trans (min_le_right ..)
    linarith only [sq_pos_of_pos he,(le_div_iff₀ hq).mp hu]
  have hw : Tendsto (fun n => q*(l*radius n+4*r)) atTop (𝓝 (q*(4*r))) := by
    simpa only [mul_zero,zero_add] using
      (((radius_lim.const_mul (l:ℝ)).add_const (4*r)).const_mul q)
  filter_upwards [risk_control W hk hc h0 ha hr hδ,hw.eventually (ge_mem_nhds hl)] with n hn hv
  intro V _ _ _ hV m hm
  refine le_trans (chance_mono _ ?_) (hn hV hm)
  intro X hx
  exact lt_of_not_ge fun h => hx (success_of_risk h (min_le_left ..)
    ((min_le_right ..).trans (min_le_left ..)) he (by rw [hV];exact hv))

end
end UE

