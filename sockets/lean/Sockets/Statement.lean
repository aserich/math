module
public import Sockets.Boundary

@[expose] public section
namespace Sockets.Statement
open Real MeasureTheory Filter Topology
noncomputable section

set_option linter.deprecated false in
abbrev Prob (X : Type) [Fintype X] := ↥(stdSimplex ℝ X)
abbrev Law (X : Type) [Fintype X] := ProbabilityMeasure (Prob X)
abbrev Obs (X : Type) := ((X → ℝ) → ℝ) → ℝ
def product {X : Type} : {d : ℕ} → (Fin d → (X → ℝ) → ℝ) → ((Fin d → X) → ℝ) → ℝ
  | 0, _, f => f Fin.elim0
  | _+1, D, f => D 0 fun x => product (Fin.tail D) fun w => f (Fin.cons x w)

variable {S Q Y A R : Type} [Fintype S] [Fintype Q] [DecidableEq Y] [Fintype A] [Fintype R] {k : ℕ}
def channel (r : Prob A) (L : A → S → ℝ) : Obs S := fun f => ∑ y, r y * f (L y)
def allOf (D : Fin k → Obs S) : Obs S := fun f => product D fun w => f fun x => ∏ i, w i x
def divergence (p : S → ℝ) (D : Obs S) :=
  D fun v => let a := ∑ x, p x * v x; a * log a - a + 1
def mean (μ : Law Q) (f : Prob Q → ℝ) := ∫ q, f q ∂(μ : Measure (Prob Q))
def project (g : S → Q) (q : Prob S) : Prob Q := by
  classical
  refine ⟨fun y => ∑ x, q x * if g x = y then 1 else 0,
    fun _ => Finset.sum_nonneg fun x _ => mul_nonneg (q.2.1 x) (by split <;> simp), ?_⟩
  rw [Finset.sum_comm]; simp [mul_ite]
def atom (x : Q) : Prob Q := by
  classical
  exact ⟨fun y => if x = y then 1 else 0, by intro y; by_cases h : x = y <;> simp [h],by simp⟩
def test (p : Prob S) (f : Prob S → ℝ) (v : S → ℝ) : ℝ := by
  classical
  let u := fun x => max (p x * v x) 0
  let r : Prob S := if h : 0 < ∑ x, u x ∧ ∀ x, 0 ≤ u x then
    ⟨fun x => u x / ∑ i, u i, fun x => div_nonneg (h.2 x) h.1.le,
     by rw [← Finset.sum_div]; exact div_self h.1.ne'⟩ else p
  exact (∑ x, u x) * f r

variable (p : Prob S) (v : Fin k → S → Q) (tag : Fin k → Y) (L : Obs S) (W : Obs (Fin k → Q))
def route (i : Fin k) (f : Fin k → ℝ) :=
  let T := Finset.univ.filter fun j => tag j = tag i
  ∑ j, (if j ∈ T then (T.card:ℝ)⁻¹ else 0) * f j
def independent (q : Fin k → Prob Q) (z : Fin k → Q) := ∏ j, q j (z j)
def incoming (μ : Fin k → Law Q) (j : Fin k) : Obs S := fun f =>
  route tag j fun i => product (fun l => mean (μ l)) fun q => W fun w =>
    f fun s => ∑ z, independent (Function.update q i (atom (v j s))) z * w z
def site (D : Fin k → Obs S) : Obs S := fun f => L fun u => allOf D fun w => f (u*w)
def fixed (μ : Fin k → Law Q) := ∀ i f, Continuous f → mean (μ i) f = route tag i fun j =>
  site L (Function.update (incoming v tag W μ) j (fun h => h 1)) (test p (f ∘ project (v j)))
def value (μ : Fin k → Law Q) :=
  divergence p (site L (incoming v tag W μ)) -
    ((k:ℝ)-1) * product (fun i => mean (μ i)) (fun q => divergence (independent q) W)

/-- Uniform matching of distinguishable sockets, preserving every class. -/
def graph (n : ℕ) : ℝ := by
  classical
  let G := {e : Equiv.Perm (Fin n × Fin k) // ∀ x, tag (e x).2 = tag x.2}
  letI : Fintype G := Fintype.ofFinite G
  exact (∑ e : G, (Fintype.card G:ℝ)⁻¹ * divergence (fun z : Fin n → S => ∏ i, p (z i))
    (fun f => allOf (fun i => fun h => L fun u => h fun z => u (z i)) fun a =>
      allOf (fun r => fun h => W fun w => h fun z => w fun j =>
        let y := e.val (r,j); v y.2 (z y.1)) fun d => f (a*d))) / n

/-- Finite reference laws and nonnegative normalized likelihood ratios. -/
theorem sockets [Nonempty S] [Nonempty Q] (r : Prob A) (s : Prob R)
    (U : A → S → ℝ) (K : R → (Fin k → Q) → ℝ)
    (hU : ∀ a x, 0 ≤ U a x) (hu : ∀ x, ∑ a, r a * U a x = 1)
    (hK : ∀ y z, 0 ≤ K y z) (hk : ∀ z, ∑ y, s y * K y z = 1) :
    let L := channel r U; let W := channel s K
    ∃ μ, fixed p v tag L W μ ∧ (∀ τ, fixed p v tag L W τ → value p v tag L W τ ≤ value p v tag L W μ) ∧
      Tendsto (graph p v tag L W) atTop (𝓝 (value p v tag L W μ)) := by
  have e {X : Type} {d : ℕ} (D : Fin d → (X → ℝ) → ℝ) (f : (Fin d → X) → ℝ) :
      product D f = Selection.tensor D f := by
    induction d with
    | zero => rfl
    | succ d ih => rw [product,Selection.tensor]; simp only [ih]
  unfold fixed value graph site incoming allOf
  simp only [e]
  exact Sockets.finite_limit p v tag (ν := r) (ω := s) hU hu hK hk

end
end Sockets.Statement
