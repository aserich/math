module
public import ModuleSAT.Survive

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {L M : Kernel G n} {P Q : Ensemble G n} {R : Row G F k n} {v : Fin k → Fin n} {p : Fin n} {u : List (AddSubgroup G)}
  {K K' : Kernel G (n+1)} {A A' : Ensemble G (n+1)}

variable [NeZero n]
  {f g : Law G → ℝ}

def satFactor (w : Marks G F k) (S : AddSubgroup G) (n : ℕ) (μ : Law G) :=
  1 - qn n * hazards w S μ

def signalError (G : Type) [AddCommGroup G] [Finite G] (n k d : ℕ) (a : ℝ) :=
  remainder G n k d (2*a) (k * (2 * stick a)) +
    qn n * (stick (2*a*(k*(k+1:ℝ))) * budget G k d)

theorem signal_avg (w : Marks G F k) (A : Ensemble G (n+1)) (d : ℕ) (hf : Tame f a)
    (S : AddSubgroup G) :
    |(oldStep w A d).E (signal S f) - (oldPins A d).E (signal S f)| ≤
      stick a * budget G k d :=
  old_change A w d _ (stick_nn hf.nn) (signal_blank hf S)

theorem signal_step (w : Marks G F k) (A : Ensemble G (n+1)) (d : ℕ) (hf : Tame f a)
    (S : AddSubgroup G) :
    |(newStep w A d).E (signal S f) -
      (oldStep w A d).E (signal S (fun μ => f μ * satFactor w S n μ))| ≤
      signalError G n k d a := by
  let g (μ : Law G) := f μ * hazards w S μ
  have he := one_replacement A w d (signal S f)
    (fun K r => -(signal S f K * failures r.1 S (proj (down K) ∘ r.2)))
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (stick_nn hf.nn)))
    (signal_osc hf S) (signal_linear hf S)
  have hh (K : Kernel G (n+1)) :
      ((rowLaw w n).E fun r => -(signal S f K * failures r.1 S (proj (down K) ∘ r.2))) =
        -1 * signal S g K := by
    simp only [show ∀ x : ℝ, -(signal S f K * x) = (-1 * signal S f K)*x from by intro;ring,
      Dist.left,row_failures]
    unfold g signal
    ring
  simp only [hh,Dist.left] at he
  have ha := signal_avg w A d (hf.mul (hazards_tame w S)) S
  change |(oldStep w A d).E (signal S g) - (oldPins A d).E (signal S g)| ≤ _ at ha
  have hs : (signal S (fun μ => f μ * satFactor w S n μ) : Rate (Config G (n+1))) =
      fun K => signal S f K - qn n * signal S g K := by
    funext K
    unfold signal g satFactor
    ring
  rw [hs,Dist.sub,Dist.left,signalError,abs_le]
  have hp := (qn_pos n).le
  constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2,
    mul_le_mul_of_nonneg_left (abs_le.mp ha).1 hp,mul_le_mul_of_nonneg_left (abs_le.mp ha).2 hp]

def freezeError (G F : Type) [AddCommGroup G] [AddCommGroup F] [Finite G] [Finite F]
    (n k d : ℕ) :=
  remainder G n k d (log (Nat.card F)) (2*k*log (Nat.card F))

theorem frozen_step (w : Marks G F k) (A : Ensemble G (n+1)) (d : ℕ) :
    |(newStep w A d).E (fun K => hsize (frozen K)) -
      (oldStep w A d).E (fun K => hsize (frozen K)) -
      qn n * (oldPins A d).E (fun K => react w (seen K))| ≤ freezeError G F n k d := by
  have hp := group_nn F
  have he := one_replacement A w d (fun K => hsize (frozen K))
    (fun K r => exposure r.1 (proj (down K) ∘ r.2))
    (show 0 ≤ 2*k*log (Nat.card F) by positivity) frozen_osc frozen_linear
  simp only [row_exposure] at he
  exact he

theorem signalError_nn (G : Type) [AddCommGroup G] [Finite G] (n k d : ℕ)
    (ha : 0 ≤ a) : 0 ≤ signalError G n k d a := by
  have he := budget_nn G k d
  have hp := qn_pos n
  have hs := scaleTV_pos
  unfold signalError remainder stick
  positivity

end
end ModuleSAT

