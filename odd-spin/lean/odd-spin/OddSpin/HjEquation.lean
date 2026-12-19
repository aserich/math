module

public import OddSpin.HjInitial

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped BigOperators NNReal

namespace OddSpin.HJ
noncomputable section

/-! Compare to the equation on all positive-semidefinite paths.
Only tests depending on the diagonal of the full path are needed. -/
variable {K : ℕ} [NeZero K]

def increasing (p : Diags K) :=
  (∀ i a, 0 ≤ p i a) ∧ ∀ i j, i ≤ j → ∀ a, p i a ≤ p j a
def hamK (b : ℝ) (p : Diags K) :=
  (∑ i, hamiltonian b (p i 0/rho b) (p i 1/rho b) (p i 2))/(K:ℝ)

def vary (q : Diags K) (j : Fin K) (a : Fin 3) (y : ℝ) : Diags K :=
  fun i r => q i r + if i=j ∧ r=a then y else 0

def gradientAt (φ : ℝ × Diags K → ℝ) (t : ℝ) (x p : Diags K) :=
  ∀ j a, HasDerivAt (fun y => φ (t,vary x j a y)) (p j a/(K:ℝ)) 0

/-- A necessary subsolution test. Take relative local maxima on
    the whole cone including its boundary and tests with positive
    semidefinite increasing diagonal gradient. -/
structure GridSubsolution (b : ℝ) (f : ℝ → PointK K → ℝ) : Prop where
  cont : Continuous (Function.uncurry f)
  bounded : ∃ L : ℝ, 0 ≤ L ∧ ∀ t, 0 ≤ t → ∀ q, f t q ≤ f 0 q + L*t
  viscosity : ∀ τ t : ℝ, 0 ≤ τ → 0 < t → ∀ (q : PointK K) (φ : ℝ × Diags K → ℝ)
      (d : ℝ) (p : Diags K), ContDiffAt ℝ 2 φ (t,diagonal q) →
      HasDerivAt (fun s => φ (s,diagonal q)) d t →
      gradientAt φ t (diagonal q) p → increasing p →
      IsLocalMax (fun a : ℝ × PointK K => f (τ+a.1) a.2 -
        φ (a.1,diagonal a.2)) (t,q) → d ≤ hamK b p

def vector (b u v w : ℝ) : Diags K :=
  fun j i => if i=0 then rho b*u else if i=1 then rho b*v else
    if j=lastK K then K*w else 0

lemma vector_inc {b u v w : ℝ} (hb : Small b) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    increasing (vector (K:=K) b u v w) := by
  have hr := hb.rho_pos
  constructor
  · intro j i; unfold vector; split_ifs <;> positivity
  intro i j hij r
  by_cases h : i = lastK K
  · have he := le_antisymm (le_lastK j) (h ▸ hij : lastK K ≤ j)
    rw [he, h]
  · unfold vector; split_ifs <;> first | exact le_rfl | positivity

theorem ham_vector {b : ℝ} (hb : Small b) (u v w : ℝ) :
    hamK b (vector (K:=K) b u v w) = hamiltonian b u v w := by
  have hk : (0:ℝ)<K := by exact_mod_cast NeZero.pos K
  simp only [hamK,vector,show (1:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 0 by decide,
    show (2:Fin 3) ≠ 1 by decide,↓reduceIte,mul_div_cancel_left₀ _ hb.rho_pos.ne',
    hamiltonian,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum,Finset.sum_ite_eq',Finset.mem_univ]
  field_simp

end
end OddSpin.HJ

