module
public import Sockets.Contact

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} {n k m d N j l : ℕ} {a b C c t δ ε : ℝ}
  {tag : Fin k → Y} {i u : Fin k} {r z : Fin n} {D E : Fin k → Rate Q}
variable [Fintype S] {M : Model S Q k} {A A' : Sheet Q k n} {e σ τ : Design n tag}
  {K L : Rate (Config S n)} {p : Dist S} {q : Dist (Config S n)}
variable [DecidableEq Y]
variable [Fintype Q] {hA : (free A).Nonempty} {R : Rate Q} {f : Dist Q → ℝ}
  {μ ν : Fin k → Trial Q}
variable [Nonempty S] [NeZero n]

variable [NeZero N] {η s h : ℝ}

omit [NeZero n] [NeZero N] [DecidableEq Y] in
theorem reserve (hn : N ≤ n) : ∃ I : Finset (Fin n), Iᶜ.card = N := by
  obtain ⟨J,_,hj⟩ := exists_subset_card_eq
    (show N ≤ (univ : Finset (Fin n)).card by simpa using hn)
  exact ⟨Jᶜ,by rw [compl_compl,hj]⟩

omit [NeZero n] [NeZero N] [DecidableEq Y] in
theorem thin (he : 0 < ε) (hc : 0 ≤ C) :
    ∃ h : ℝ, 0 < h ∧ 2*h ≤ 1 ∧ 2*h*C ≤ ε := by
  let h := min (1/2) (ε/(2*(C+1)))
  have hh : 0 < h := by unfold h;positivity
  have ha : h*(2*(C+1)) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  exact ⟨h,hh,by linarith [show h ≤ 1/2 from min_le_left _ _],by linarith⟩

omit [NeZero n] [NeZero N] in
theorem Ready.lower (l : Ready M tag b) (p : Dist Q)
    (ho : Maximum M (stage Q k 1) c) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, c - ε ≤ density M tag n := by
  obtain ⟨C,hC,hc⟩ := phi_cap b
  obtain ⟨h,hh,h1,h2⟩ := thin (show 0 < ε/2 by positivity)
    (add_nonneg hC.le (show 0 ≤ 2*roof k b from mul_nonneg (by norm_num) l.nn))
  filter_upwards [eventually_positive,ceiling_bounds hh,
    l.contact p (show 0 < ε/4 by positivity) (show 0 < h/2 by positivity) hh]
    with n hn hw hv
  obtain ⟨N,hp,hl,hr⟩ := hw
  have hN : N ≤ n := Nat.cast_le.mp (hr.trans (mul_le_of_le_one_left (by positivity) h1))
  obtain ⟨I,hI⟩ := reserve hN
  have hi : (I.card:ℝ) + N = n := by
    exact_mod_cast (show I.card + N = n by
      rw [← hI,card_compl,Fintype.card_fin,Nat.add_sub_of_le
        ((card_le_univ I).trans_eq (Fintype.card_fin _))])
  have ht : (I.card:ℝ)/n ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one (cast_pos n)).mpr (by linarith [cast_pos N])⟩
  obtain ⟨ν,hν,hj⟩ := saturation l.sound ho ht hc
  have hz := hv N hl hN (cold Q k I) (legal_cold I l.ge)
    (by rw [free_cold,hI];linarith)
  rw [schedule_cold] at hz
  have ha := (hz ν hν).trans (add_le_add (l.pin_cost (legal_cold I l.ge) N) le_rfl)
  have hc' := mul_le_mul_of_nonneg_left hj (cast_pos n).le
  have hk : (n:ℝ) * (1-(I.card:ℝ)/n) = N := by
    rw [mul_sub,mul_one,mul_div_cancel₀ _ (cast_pos n).ne']
    linarith
  rw [mul_sub,← mul_assoc,hk] at hc'
  have hu := mul_le_mul_of_nonneg_right hr (add_nonneg hC.le
    (show 0 ≤ 2*roof k b from mul_nonneg (by norm_num) l.nn))
  rw [density,le_div_iff₀ (cast_pos n)]
  change (c-ε)*n ≤ totalGain M tag (full Q k n)
  linarith [l.cold_le I,mul_le_mul_of_nonneg_right h2 (cast_pos n).le]

end
end Sockets

