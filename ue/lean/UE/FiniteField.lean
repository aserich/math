module
public import UE.Readout
public import UE.Constant
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.FieldTheory.Finiteness

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {k n m l j : ℕ} {a c b p s y z ε δ : ℝ}


namespace FieldRows

variable {V M K : Type} [Fintype M] [Field K]
  (w : M → Fin k → K) (hw : ∀ i j, w i j ≠ 0) (rhs : M → K) (P : UE.Dist M)

def rules (w : M → Fin k → K) (hw : ∀ i j, w i j ≠ 0)
    (rhs : M → K) (P : UE.Dist M) : UE.Rules K M k where
  law := P
  test i v := ∑ j, w i j * v j = rhs i
  ue := by
    intro i j v
    let T := ∑ h ∈ univ \ {j}, w i h * v h
    have hu (x : K) :
        (∑ h, w i h * Function.update v j x h) = w i j * x + T := by
      convert sum_update_of_mem (mem_univ j) (fun h => w i h * v h) (w i j * x) using 1
      refine sum_congr rfl fun h _ => ?_
      by_cases hh : h = j <;> simp [hh]
    simp only [hu]
    refine ⟨(rhs i - T) / w i j, ?_, ?_⟩
    · simp only [mul_div_cancel₀ _ (hw i j), sub_add_cancel]
    · intro a ha
      exact (eq_div_iff (hw i j)).mpr (by rw [mul_comm, ← ha, add_sub_cancel_right])

def system (X : Sample V M m k) : (V → K) →ₗ[K] (Fin m → K) where
  toFun v i := ∑ j, w (X.2 i) j * v (X.1 i j)
  map_add' u v := by ext; simp [mul_add, sum_add_distrib]
  map_smul' c v := by ext; simp [mul_sum, mul_left_comm]

theorem solves_iff (X : Sample V M m k) (v : V → K) :
    solves (rules w hw rhs P) X v ↔ system w X v = rhs ∘ X.2 :=
  Iff.intro (fun h => funext h) (fun h => congrFun h)

variable [Fintype K] [Fintype V] [DecidableEq V]

open scoped Classical

def fiber (X : Sample V M m k) (v : V → K) (hv : solves (rules w hw rhs P) X v) :
    ↥(pool (rules w hw rhs P) X) ≃ LinearMap.ker (system w X) where
  toFun u := ⟨u.1 - v, by
    rw [LinearMap.mem_ker, map_sub, (solves_iff w hw rhs P X _).mp (mem_filter.mp u.2).2,
      (solves_iff w hw rhs P X v).mp hv, sub_self]⟩
  invFun u := ⟨u.1 + v, mem_filter.mpr ⟨mem_univ _, by
    rw [solves_iff, map_add, LinearMap.mem_ker.mp u.2, zero_add]
    exact (solves_iff w hw rhs P X v).mp hv⟩⟩
  left_inv u := Subtype.ext (sub_add_cancel _ _)
  right_inv u := Subtype.ext (add_sub_cancel_right _ _)


def rowRank (X : Sample V M m k) := Module.finrank K (system w X).range

theorem normalized_rank (X : Sample V M m k) (h : 0 < found (rules w hw rhs P) X) :
    normalized (rules w hw rhs P) X = (Fintype.card K:ℝ)^(m - rowRank w X) := by
  obtain ⟨v,hv⟩ := (found_pos _ _).mp h
  let L := system w X
  let : Fintype L.ker := Fintype.ofFinite _
  have hcard := Fintype.card_congr (fiber w hw rhs P X v hv)
  rw [Fintype.card_coe, Module.card_eq_pow_finrank (K := K)] at hcard
  have hn := L.finrank_range_add_finrank_ker
  have hb := L.range.finrank_le
  rw [Module.finrank_pi] at hn hb
  rw [Fintype.card_fin] at hb
  rw [normalized_eq,hcard,Nat.cast_pow,div_eq_iff (by positivity),← pow_add,← pow_add]
  congr 1
  change Module.finrank K L.ker + m = m - Module.finrank K L.range + Fintype.card V
  omega

variable [DecidableEq K]

omit [DecidableEq K] in
theorem rank_of_success [Nonempty V] (X : Sample V M m k) (h : successful (rules w hw rhs P) X l (1/2)) :
    rowRank w X = m := by
  have hb := (system w X).range.finrank_le
  rw [Module.finrank_pi,Fintype.card_fin] at hb
  change rowRank w X ≤ m at hb
  have ht := h.2.1
  rw [normalized_rank w hw rhs P X h.1] at ht
  by_contra he
  have hq : (2:ℝ) ≤ Fintype.card K := by exact_mod_cast (show 2 ≤ Fintype.card K from Fintype.one_lt_card)
  have := pow_le_pow_right₀ (a := (Fintype.card K:ℝ)) (by linarith : 1 ≤ (Fintype.card K:ℝ))
    (show 1 ≤ m - rowRank w X by omega)
  rw [pow_one] at this
  linarith [(abs_le.mp ht).2]

theorem full_rank (hk : 3 ≤ k)
    (hz : 0 < z) (he : truncMean z = k)
    (h0 : 0 ≤ a) (ha : a < density k z) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      Fintype.card V = n → ∀ {m : ℕ}, (m:ℝ) ≤ a*n → ∀ mode,
      chance (law (rules w hw rhs P) mode V m) (fun X => rowRank w X ≠ m) ≤ δ := by
  filter_upwards [low_threshold (rules w hw rhs P) hk hz he h0 ha 0
    (by norm_num : (0:ℝ) < 1 / 2) hδ] with n hn
  intro V _ _ _ hV m hm mode
  refine le_trans (chance_mono _ ?_) (hn hV hm mode)
  exact fun X hf hs => hf (rank_of_success w hw rhs P X hs)

end FieldRows

