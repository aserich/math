module
public import Sockets.Precise

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} {n k N : ℕ} {a b C t δ ε : ℝ} {I : Finset (Fin n)}
  {tag : Fin k → Y} {i j : Fin k} {r : Fin n} {ρ : Pattern k}
  {e : Design n tag} {v : Design (n+1) tag}

variable {Bf : Buffers I k}

variable [Fintype S] [Fintype Q] [DecidableEq Y] [Nonempty S] [NeZero n]
  {M : Model S Q k} {Ψ : Tests Q k} {α₀ : ℝ} [NeZero N]

variable {h c : ℝ} {U : (Fin k → Trial Q) → Dist S → ℝ}

def losses (k n N : ℕ) (b C : ℝ) (s : ℕ) :=
  N * ((4*(s:ℝ) + 2*(k*C))/(n+1:ℝ)) +
        (3*(k:ℝ)^3*(8*roof k b + 2*(k*C))) / ((n:ℝ)+1)

/-- Here t is the fraction of live factors after inserting the new batch. -/
theorem Ready.growth (l : Ready M tag b) (hΨ : Balanced Ψ)
    (hc : 0 ≤ C) (hp : ∀ j μ p, |inspectAt M Ψ j μ p| ≤ C)
    (Bf : Buffers I k) (hz : δ*n ≤ Iᶜ.card) (r : Precise M tag n N b δ ε Ψ)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (ht' : t = ((grown I).card:ℝ)/(n+1:ℝ))
    (hw : ∀ μ, insertion M t μ ≤ c+penaltySum Ψ μ (B M (stage Q k t) μ)) :
    (1-t)*(pinTotal M tag (cold Q k (grown I)) N - pinTotal M tag (cold Q k I) N) ≤
      (1-t)*c + (2+k:ℝ)*ε + losses k n N b C (Fintype.card S) := by
  let P := chance tag (grown I)
  have hc' : Choice P M.routing t := by
    rw [ht',l.routing,← Nat.cast_succ];exact chance_law _ _
  have hid := l.ideal (Bf.base_free Q) N hc' ht hΨ hw
  have ha : |1-t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hb := (le_abs_self _).trans (l.bill_bound Bf hΨ hc hp ha N)
  have hm := r.mean l Bf hz ha
  have hs := r.subtract l Bf hz
  have hs' := (mul_le_of_le_one_left (abs_nonneg _) ha).trans hs
  rw [← abs_mul] at hs'
  unfold P at hid
  unfold losses
  linarith [(abs_le.mp hs').1]

omit [NeZero n] [NeZero N] [DecidableEq Y] in
theorem level (I : Finset (Fin n)) :
    1 - ((grown I).card:ℝ)/(n+1:ℝ) = (Iᶜ.card:ℝ)/(n+1:ℝ) := by
  have hh : (I.card:ℝ) + Iᶜ.card = n := by
    exact_mod_cast (show I.card + Iᶜ.card = n by
      rw [card_compl,Fintype.card_fin,Nat.add_sub_of_le
        ((card_le_univ I).trans_eq (Fintype.card_fin _))])
  rw [grown_card,Nat.cast_succ]
  field_simp
  linarith

omit [NeZero n] [NeZero N] [DecidableEq Y] in
theorem level_mem (I : Finset (Fin n)) : ((grown I).card:ℝ)/(n+1:ℝ) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by positivity,sub_nonneg.mp (by rw [level];positivity)⟩

end
end Sockets

