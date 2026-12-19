module
public import ModuleSAT.Moment

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

abbrev Batch (G F : Type) [AddCommGroup G] [AddCommGroup F] (k n m : ℕ) :=
  Config (Row G F k n) m

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {L M : Kernel G n} {P Q : Ensemble G n} {R : Row G F k n} {v : Fin k → Fin n} {p : Fin n} {u : List (AddSubgroup G)}
  {Z Z' : Batch G F k n m} {M' N' D' : ℕ → ℕ} {H J : AddSubgroup F}

def homogeneous (Z : Batch G F k n m) := (mat Z).ker
def rawLog (Z : Batch G F k n m) := hsize (homogeneous Z)
def normalized (Z : Batch G F k n m) := rawLog Z / n

def skip (Z : Batch G F k n m) (e : Fin m) : Kernel G n :=
  ⨅ i, ⨅ _ : i ≠ e, (lin (Z i)).ker

section
omit [Finite G] [Finite F]

theorem mem_hom {z : Config G n} :
    z ∈ homogeneous Z ↔ ∀ i, lin (Z i) z = 0 := by
  simp only [homogeneous,AddMonoidHom.mem_ker,funext_iff,mat_apply,Pi.zero_apply]

theorem homogeneous_eq (Z : Batch G F k n m) :
    homogeneous Z = ⨅ i, (lin (Z i)).ker := by
  ext
  simp only [mem_hom,AddSubgroup.mem_iInf,AddMonoidHom.mem_ker]

theorem homogeneous_cons (Z : Batch G F k n m) (r : Row G F k n) :
    homogeneous (Fin.cons r Z) = homogeneous Z ⊓ (lin r).ker := by
  ext
  simp [mem_hom,Fin.forall_fin_succ,and_comm]

theorem mem_skip {z : Config G n} {e : Fin m} :
    z ∈ skip Z e ↔ ∀ i, i ≠ e → lin (Z i) z = 0 := by
  simp [skip,AddSubgroup.mem_iInf,AddMonoidHom.mem_ker]

theorem hom_update (Z : Batch G F k n m) (e : Fin m) (r : Row G F k n) :
    homogeneous (Function.update Z e r) = skip Z e ⊓ (lin r).ker := by
  ext z
  rw [mem_hom,AddSubgroup.mem_inf,mem_skip,AddMonoidHom.mem_ker]
  constructor
  · intro h
    exact ⟨fun i hi => by simpa [hi] using h i,by simpa using h e⟩
  rintro ⟨h,hh⟩ i
  by_cases hi : i = e
  · simpa [hi]
  rw [Function.update_of_ne hi]
  exact h i hi

theorem hom_skip (Z : Batch G F k n m) (e : Fin m) :
    homogeneous Z = skip Z e ⊓ (lin (Z e)).ker := by
  simpa only [Function.update_eq_self] using hom_update Z e (Z e)

end

theorem raw_sensitivity (Z : Batch G F k n m) (e : Fin m) (r : Row G F k n) :
    |rawLog Z - rawLog (Function.update Z e r)| ≤ log (Nat.card F) := by
  have he (v : Row G F k n) := lin_cost (skip Z e) v
  have hh (v : Row G F k n) := cost_nonneg (lin v).ker (skip Z e)
  rw [rawLog,rawLog,hom_update,hom_skip Z e,abs_le]
  unfold cost at he hh
  constructor <;> linarith [he r,he (Z e),hh r,hh (Z e)]

variable [NeZero n]

def draws (w : Marks G F k) (n : ℕ) [NeZero n] (m : ℕ) :=
  iid (rowLaw w n) m

theorem draws_image (w : Marks G F k) (m : ℕ) :
    (draws w n m).image homogeneous = copies (rowCut w n) m := by
  rw [draws,rowCut,copies_image]
  exact congrArg _ (funext homogeneous_eq)

theorem draws_log (w : Marks G F k) (m : ℕ) :
    (draws w n m).E rawLog = rankMean w n m := by
  rw [rankMean,← draws_image,Dist.image_E];rfl

theorem draws_norm (w : Marks G F k) (m : ℕ) :
    (draws w n m).E normalized = rankMean w n m / n := by
  unfold normalized
  rw [Dist.div,draws_log]

theorem raw_mgf_tail (w : Marks G F k) (m : ℕ)
    (hs : 0 < s) (hb : s*log (Nat.card F) ≤ 1) (t : ℝ) :
    chance (draws w n m) (fun Z => t ≤ |rawLog Z - rankMean w n m|) ≤
      2 * exp (m*(s*log (Nat.card F))^2-s*t) := by
  rw [← draws_log]
  exact iid_tails (rowLaw w n) raw_sensitivity hs hb t

end
end ModuleSAT

