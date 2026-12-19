module
public import Mathlib.Analysis.Convex.Birkhoff
public import Robustness.Complement

@[expose] public section
noncomputable section
open MultiView.Many Matrix Finset
namespace RowLP.Small
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem single {V : Type*} [Fintype V] [LinearOrder V] (r : V) {z : Tuple V (Fin 1) → ℝ}
    (hz : Rows z) : z = truth r := by
  funext e
  have ht := Separation.total hz r
  rw [Fintype.sum_unique] at ht
  rw [Subsingleton.elim e (default : Tuple V (Fin 1)),truth, ite_eq_left (Subsingleton.elim ..)]
  simpa using ht

def pair : I × I ≃ Tuple (Fin 2) I where
  toFun t := ![t.1,t.2]
  invFun e := (e 0,e 1)
  left_inv t := rfl
  right_inv e := by funext i; fin_cases i <;> rfl

def arr (z : Tuple (Fin 2) I → ℝ) : Matrix I I ℝ := .of fun i j => z ![i,j]

theorem doubly {z : Tuple (Fin 2) I → ℝ} (hz : Rows z) :
    arr z ∈ doublyStochastic ℝ I := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun _ _ => hz.nonneg _, fun i => ?_,fun j => ?_⟩
  · have h := hz.rows 0 i
    rw [← pair.sum_comp, Fintype.sum_prod_type] at h
    change (∑ j, ∑ k, if j = i then z ![j,k] else 0) = 1 at h
    rw [sum_comm] at h
    simpa [arr] using h
  · have h := hz.rows 1 j
    rw [← pair.sum_comp, Fintype.sum_prod_type] at h
    change (∑ i, ∑ k, if k = j then z ![i,k] else 0) = 1 at h
    simpa [arr] using h

def byPerm (σ : Equiv.Perm I) : Orders (Fin 2) I := ![Equiv.refl _,σ.symm]

omit [Fintype I] in
theorem entry (σ : Equiv.Perm I) (e : Tuple (Fin 2) I) :
    σ.permMatrix ℝ (e 0) (e 1) = plan (byPerm σ) (truth 0) e := by
  have h : reindex (byPerm σ) e = MultiView.Many.diag (reindex (byPerm σ) e 0) ↔
      σ (e 0) = e 1 := by
    constructor
    · intro he
      exact σ.eq_symm_apply.mp (congrFun he 1).symm
    · intro he
      funext i
      fin_cases i
      · rfl
      · exact (σ.eq_symm_apply.mpr he).symm
  simp [plan,truth,h,Equiv.Perm.permMatrix,PEquiv.toMatrix_apply,Equiv.toPEquiv_apply,eq_comm]


theorem two_views (w : Tuple (Fin 2) I → ℝ) :
    ∃ σ : Orders (Fin 2) I, Feasible (plan σ (truth 0)) ∧
      ∀ z, Rows z → value w z ≤ value w (plan σ (truth 0)) := by
  let f (σ : Equiv.Perm I) := value w (plan (byPerm σ) (truth 0))
  obtain ⟨π,_,hπ⟩ := exists_max_image univ f univ_nonempty
  refine ⟨byPerm π,feasible _ (truth_feasible _),fun z hz => ?_⟩
  obtain ⟨p,hp,hs,h⟩ := exists_eq_sum_perm_of_mem_doublyStochastic (doubly hz)
  have he (e : Tuple (Fin 2) I) :
      z e = ∑ σ, p σ * plan (byPerm σ) (truth 0) e := by
    have hh := congrArg (fun M => M (e 0) (e 1)) h
    have hi : ![e 0,e 1] = e := pair.right_inv e
    simpa only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,entry,arr,of_apply,hi] using hh.symm
  calc
    value w z = ∑ σ, p σ * f σ := by
      unfold f value
      simp_rw [he, sum_mul, mul_assoc, mul_sum]
      rw [sum_comm]
    _ ≤ ∑ σ, p σ * f π := sum_le_sum fun σ hm => mul_le_mul_of_nonneg_left (hπ σ hm) (hp σ)
    _ = _ := by rw [← sum_mul,hs,one_mul]

