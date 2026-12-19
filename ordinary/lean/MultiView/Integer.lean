module

public import MultiView.FiniteResult

@[expose] public section

/-! An executable integer-only calculation of the objective from stored codes. -/

namespace MultiView.Many.Finite
open MultiView.Gaussian Matrix Finset Filter Topology MeasureTheory

def numerator {k : ℕ} (p : Fin (k+1)) : ℕ :=
  if 2 ≤ p.val then (p.val-1)*(k.factorial / p.val) else 0

def halfDen (k N : ℕ) := k.factorial^2 * N^3

def line {k : ℕ} (N : ℕ) (s A : ℤ) (p : Fin (k+1)) : ℤ :=
  2*(k.factorial:ℤ)*numerator p*s - (numerator p:ℤ)^2*N*A

def maximum (k N : ℕ) (s A : ℤ) : ℤ :=
  univ.sup' univ_nonempty (line (k := k) N s A)

variable {V I D : Type*} [Fintype V] [LinearOrder V] [Fintype D]

def intRaw (z : Records V I D) (e : Tuple V I) (p : Edge V) : ℤ :=
  ∑ d, ∑ f,
    z.observations ((p.val.1,e p.val.1),d) * z.covariance p d f *
      z.observations ((p.val.2,e p.val.2),f)

def intEnergy (z : Records V I D) (p : Edge V) : ℤ :=
  ∑ f, ∑ d, z.covariance p d f * z.covariance p d f

/-- Given the stored data and the published grid denominator, compute a
coefficient of the linear objective using integer arithmetic alone. -/
def integerWeight (N : ℕ) (z : Records V I D) (e : Tuple V I) : ℤ :=
  let k := Fintype.card V
  let T := halfDen k N
  ((∑ p, maximum k N (intRaw z e p) (intEnergy z p)) + (T:ℤ)) / (2*(T:ℤ))

noncomputable section

theorem ratio {k : ℕ} (p : Fin (k+1)) :
    fwd p = (numerator p:ℝ) / k.factorial := by
  unfold numerator fwd
  split
  · next h =>
    have hp : 0 < p.val := by omega
    have hk : p.val ≤ k := by omega
    have he : ((k.factorial / p.val : ℕ):ℝ) * p.val = (k.factorial:ℝ) := by
      exact_mod_cast Nat.div_mul_cancel (Nat.dvd_factorial hp hk)
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ p.val),Nat.cast_one]
    have hf : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
    rw [div_eq_div_iff (by positivity) hf.ne']
    rw [mul_assoc, he]
  · simp

theorem line_eq {k N : ℕ} (h : 0 < N) (s A : ℤ) (p : Fin (k+1)) :
    (line N s A p:ℝ) / (2*(halfDen k N:ℝ)) =
    piece ((s:ℝ)/(N:ℝ)^3) ((A:ℝ)/(N:ℝ)^2) (fwd p) := by
  have hf : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [ratio, line, halfDen, piece]
  push_cast
  field_simp

theorem maximum_eq {N : ℕ} (k : ℕ) (h : 0 < N) (s A : ℤ) :
    (maximum k N s A:ℝ) / (2*(halfDen k N:ℝ)) =
    score k ((A:ℝ)/(N:ℝ)^2) ((s:ℝ)/(N:ℝ)^3) := by
  have ht : 0 < halfDen k N := by
    have := Nat.factorial_pos k
    unfold halfDen
    positivity
  apply le_antisymm
  · obtain ⟨p,hp,hv⟩ := exists_mem_eq_sup' univ_nonempty (line (k := k) N s A)
    rw [maximum,hv,line_eq h]
    exact le_sup' (fun p : Fin (k+1) =>
      piece ((s:ℝ)/(N:ℝ)^3) ((A:ℝ)/(N:ℝ)^2) (fwd p)) hp
  · unfold score
    apply sup'_le
    intro p hp
    rw [← line_eq h]
    exact div_le_div_of_nonneg_right (by exact_mod_cast le_sup' (line (k := k) N s A) hp)
      (by positivity)


def decodePairs (N : ℕ) (z : Records V I D) (p : Edge V) : Matrix D D ℝ :=
  Matrix.of fun d f => (z.covariance p d f:ℝ)/N

def decodeRows (N : ℕ) (z : Records V I D) (t : Coord V I D) : ℝ := (z.observations t:ℝ)/N

omit [Fintype V] in
theorem energy_eq (N : ℕ) (z : Records V I D) (p : Edge V) :
    (intEnergy z p:ℝ)/(N:ℝ)^2 = frob (decodePairs N z p) := by
  simp only [intEnergy,Int.cast_sum,Int.cast_mul,Finset.sum_div,frob,dotProduct,decodePairs,
    Matrix.of_apply,div_mul_div_comm,pow_two]

omit [Fintype V] in
theorem raw_eq (N : ℕ) (z : Records V I D) (e : Tuple V I) (p : Edge V) :
    (intRaw z e p:ℝ)/(N:ℝ)^3 = pairValue (decodePairs N z) (decodeRows N z) (entry e p) := by
  rw [raw_formula]
  simp only [intRaw,Int.cast_sum,Int.cast_mul,Finset.sum_div,entry,left,right,decodeRows,
    decodePairs,Matrix.of_apply,div_mul_div_comm,pow_succ,pow_zero,one_mul]

theorem integer_eq (m : ℕ) (z : Records V I D) (e : Tuple V I) :
    integerWeight (scale V D m) z e = objective m z e := by
  let k := Fintype.card V
  let N := scale V D m
  let T := halfDen k N
  let S := ∑ p, maximum k N (intRaw z e p) (intEnergy z p)
  have hn := scale_pos V D m
  have ht : 0 < T := by
    have := Nat.factorial_pos k
    unfold T halfDen N
    positivity
  have he : (S:ℝ) / (2*(T:ℝ)) = costs (decodePairs N z) (decodeRows N z) e := by
    simp only [S,T,N,Int.cast_sum,Finset.sum_div,maximum_eq k hn, energy_eq, raw_eq]
    rfl
  change (S + (T:ℤ)) / (2*(T:ℤ)) =
    ⌊costs (decodePairs N z) (decodeRows N z) e + 1/2⌋
  rw [← he, show (S:ℝ)/(2*(T:ℝ)) + 1/2 = ((S + (T:ℤ):ℤ):ℝ)/((2*(T:ℤ):ℤ):ℝ) by
    push_cast
    field_simp]
  rw [Int.floor_div_cast_of_nonneg (by positivity), Int.floor_intCast]


/-- Main finite-input theorem for the executable integer objective and
the explicit constraint matrix. Failure includes nonexistence of an
optimizer or a wrong answer by any optimizer for any display order. -/
theorem integer_recovery {F : ℕ → Type*} [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (a : V) (C : ∀ n, Joint V (F n))
    (pop : ∀ᶠ n in Filter.atTop, (C n).PosDef)
    (weak : ∀ h : ℝ, 0 < h → ∀ᶠ n in Filter.atTop, MultiView.Information.Small (C n) h)
    {ε : ℝ} (he : 0 < ε) (info : Sufficient C ε) :
    Filter.Tendsto (fun n =>
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Input V (Fin n) (F n)))).real
        {x | ∃ σ : Orders V (Fin n),
          let Y := display σ (synth (Fin n) (C n) *ᵥ x.ofLp)
          let m := bound V (F n) n
          let z := encode m (pairs (C n)) Y
          ¬Program.Solves a σ (integerWeight (scale V (F n) m) z)})
      Filter.atTop (nhds 0) := by
  have heq (n m : ℕ) (z : Records V (Fin n) (F n)) :
      integerWeight (scale V (F n) m) z = objective m z :=
    funext (integer_eq m z)
  simpa only [heq] using recovery a C pop weak he info


/-- The observable output relation obtained by reading positive tuple
masses in an optimal solution. -/
def reports (x : Program.Column V I → ℝ) (a b : V) (i j : I) : Prop :=
  ∃ e : Tuple V I, e a = i ∧ e b = j ∧ 0 < Program.tupleMass x e

/-- The optimal tuple masses determine each relative permutation exactly. -/
theorem readout [Fintype I] [DecidableEq I] {a : V} {σ : Orders V I} {w : Tuple V I → ℤ}
    (h : Program.Solves a σ w) {x : Program.Column V I → ℝ} (hx : Program.Optimal w x)
    (b : V) (i j : I) :
    reports x a b i j ↔ j = (σ b).symm (σ a i) := by
  unfold reports
  rw [h.2 x hx]
  constructor
  · rintro ⟨e,hi,hj,he⟩
    have hdiag : reindex σ e = diag (reindex σ e a) := by
      by_contra hn
      simp [plan,truth,hn] at he
    have hh : σ b (e b) = σ a (e a) := congrFun hdiag b
    rw [hi,hj] at hh
    exact (Equiv.eq_symm_apply _).mpr hh
  · rintro rfl
    let e (v : V) := (σ v).symm (σ a i)
    have hd : reindex σ e = diag (σ a i) := by funext v; simp [reindex,diag,e]
    refine ⟨e,by simp [e],rfl,?_⟩
    rw [plan,hd,truth,ite_eq_left (show diag (σ a i) = diag (diag (σ a i) a) from rfl)]
    exact zero_lt_one

end
end MultiView.Many.Finite
