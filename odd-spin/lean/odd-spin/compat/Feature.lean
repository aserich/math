-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import TaylorSign

@[expose] public section


open Filter Topology
namespace PartOneProof.Kernel

noncomputable section

/-!
An independent proof of the required Gram expansion by iterating power
means. No random tree or differentiation formula enters this construction.
-/

def Represented {X : Type*} (K : X → X → ℝ) : Prop :=
  ∃ (I : Type) (φ : X → I → ℝ), ∀ x y, HasSum (fun i => φ x i * φ y i) (K x y)

namespace Represented

variable {X Y : Type*} {K L : X → X → ℝ}

theorem simple (f : X → ℝ) : Represented (fun x y => f x * f y) :=
  ⟨Unit,fun x _ => f x, fun _ _ => hasSum_unique _⟩

theorem congr (h : Represented K) (he : ∀ x y, K x y = L x y) : Represented L :=
  (show K=L from funext (fun x => funext (he x))) ▸ h

theorem pullback (h : Represented K) (f : Y → X) :
    Represented (fun x y => K (f x) (f y)) := by
  obtain ⟨I,φ,hφ⟩ := h
  exact ⟨I,φ ∘ f,fun x y => hφ (f x) (f y)⟩

theorem mul (hk : Represented K) (hl : Represented L) :
    Represented (fun x y => K x y * L x y) := by
  obtain ⟨I,φ,hφ⟩ := hk
  obtain ⟨J,ψ,hψ⟩ := hl
  refine ⟨I × J,fun x i => φ x i.1 * ψ x i.2,?_⟩
  intro x y
  have ha := hφ x y
  have hb := hψ x y
  have hm := (ha.summable.norm.mul_norm hb.summable.norm).of_norm
  refine (ha.mul hb hm).congr_fun ?_
  intro i
  ring

theorem pow (h : Represented K) (n : ℕ) : Represented (fun x y => K x y ^ (n+1)) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    exact (ih.mul h).congr fun x y => (pow_succ _ _).symm

theorem scale (h : Represented K) {c : ℝ} (hc : 0 ≤ c) :
    Represented (fun x y => c*K x y) := by
  obtain ⟨I,φ,hφ⟩ := h
  refine ⟨I, fun x i => Real.sqrt c * φ x i, ?_⟩
  intro x y
  refine ((hφ x y).mul_left c).congr_fun ?_
  intro i
  rw [mul_mul_mul_comm, Real.mul_self_sqrt hc]

theorem series {P : ℕ → X → X → ℝ} (hp : ∀ n, Represented (P n))
    (hs : ∀ x y, HasSum (fun n => P n x y) (K x y)) : Represented K := by
  classical
  unfold Represented at hp
  choose I φ hφ using hp
  let ψ := fun x (i : Σ n, I n) => φ i.1 x i.2
  have diag (x : X) : Summable (fun i => ψ x i * ψ x i) := by
    refine (summable_sigma_of_nonneg (fun _ => mul_self_nonneg _)).mpr ?_
    refine ⟨fun n => (hφ n x x).summable,?_⟩
    exact (hs x x).summable.congr (fun n => (hφ n x x).tsum_eq.symm)
  refine ⟨Σ n, I n, ψ, ?_⟩
  intro x y
  refine (hs x y).sigma_of_hasSum (fun n => hφ n x y) ?_
  apply summable_abs_iff.mp
  apply ((diag x).add (diag y)).of_nonneg_of_le (fun _ => abs_nonneg _)
  intro i
  change |ψ x i * ψ y i| ≤ ψ x i * ψ x i + ψ y i * ψ y i
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (ψ x i - ψ y i),sq_nonneg (ψ x i + ψ y i)]

theorem fractional (h : Represented K) (hb : ∀ x y, |K x y| < 1)
    {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1) :
    Represented (fun x y => 1-(1-K x y)^q) :=
  series (fun n => (h.pow n).scale (Binomial.signed_coef_nonneg hq.le hq' n))
    (fun x y => Binomial.signed_sum q (hb x y))

theorem log (h : Represented K) (hb : ∀ x y, |K x y| < 1) :
    Represented (fun x y => -Real.log (1-K x y)) := by
  apply series (fun n => (h.pow n).scale (show 0 ≤ ((n:ℝ)+1)⁻¹ by positivity))
  intro x y
  refine (Real.hasSum_pow_div_log_of_abs_lt_one (hb x y)).congr_fun ?_
  intro i
  rw [div_eq_mul_inv,mul_comm]

end Represented

end
end PartOneProof.Kernel

