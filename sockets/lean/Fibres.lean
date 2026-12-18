import Counting
open Real Finset Filter Topology
open scoped symmDiff
noncomputable section
namespace Codes.Pools
variable {n : ℕ}

def translate (z : Labels n) : Equiv.Perm (Labels n) where
  toFun x := (x.1 ∆ z.1, x.2 ∆ z.2)
  invFun x := (x.1 ∆ z.1, x.2 ∆ z.2)
  left_inv _ := by simp
  right_inv _ := by simp

/-- Each observation says whether exactly one endpoint has label one. -/
def parity (e : Wiring n) (z : Labels n) (i : Sockets n) : Prop :=
  ¬ (i.1 ∈ z.1 ↔ (e i).1 ∈ z.2)

theorem compatible (e : Wiring n) (z x : Labels n) :
    parity e (translate z x) = parity e z ↔
      (ports x.1).map e.toEmbedding = ports x.2 := by
  have he (y : Sockets n) :
      e y ∈ (ports x.1).map e.toEmbedding ↔ y.1 ∈ x.1 := by
    change e.toEmbedding y ∈ (ports x.1).map e.toEmbedding ↔ _
    simp [ports]
  rw [funext_iff,Finset.ext_iff]
  conv_rhs => rw [e.surjective.forall]
  apply forall_congr'
  intro i
  rw [he,propext_iff]
  simp only [parity,translate,Equiv.coe_fn_mk,Finset.mem_symmDiff,ports,mem_product,
    mem_univ,and_true]
  tauto

open scoped Classical
def fibre (e : Wiring n) (z : Labels n) := univ.filter fun x => parity e x = parity e z

theorem fibre_size (e : Wiring n) (z : Labels n) : ((fibre e z).card : ℝ) = count e := by
  have h (x : Labels n) : hit (ports x.1) (ports x.2) e =
      if parity e (translate z x) = parity e z then (1:ℝ) else 0 := by
    simp [hit,compatible]
  unfold count
  simp_rw [h]
  rw [Equiv.sum_comp (translate z) (fun x => if parity e x = parity e z then (1:ℝ) else 0)]
  simp [fibre]

/-- Every fair input induces a uniform posterior on its parity fibre. -/
def entropyRate (n : ℕ) :=
  (Selection.Dist.uniform (Wiring n)).E (fun e =>
    (Selection.Dist.uniform (Labels n)).E fun z => log (fibre e z).card) / (2*n) / log 2

theorem positive (e : Wiring n) : 1 ≤ count e := by
  let z : Labels n := (∅,∅)
  rw [← fibre_size e z]
  exact_mod_cast card_pos.mpr (show (fibre e z).Nonempty from ⟨z,by simp [fibre]⟩)

theorem bounds (n : ℕ) : entropyRate n ∈ Set.Icc (0:ℝ)
    (log ((n:ℝ)+1) / (2*n) / log 2) := by
  simp only [entropyRate,fibre_size,Selection.Dist.const]
  have hl : 0 ≤ log 2 := log_nonneg (by norm_num)
  constructor
  · exact div_nonneg (div_nonneg ((Selection.Dist.const _ 0).symm.le.trans
      (Selection.Dist.mono _ fun e => log_nonneg (positive e))) (by positivity)) hl
  apply div_le_div_of_nonneg_right _ hl
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Selection.Dist.uniform_E]
  have hc : (0:ℝ) < Fintype.card (Wiring n) := by positivity
  apply (div_le_iff₀ hc).mpr
  have he (e : Wiring n) : log (count e) ≤ log ((n:ℝ)+1) + (count e/((n:ℝ)+1) - 1) := by
    have h := zero_lt_one.trans_le (positive e)
    have ht := log_le_sub_one_of_pos (div_pos h (by positivity : 0 < (n:ℝ)+1))
    rw [log_div h.ne' (by positivity)] at ht
    linarith
  refine (sum_le_sum (s:=univ) (fun e _ => he e)).trans ?_
  rw [sum_add_distrib,sum_sub_distrib,← sum_div,sum_const,sum_const,
    card_univ,nsmul_eq_mul,nsmul_eq_mul]
  have ht := (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
    ((expected_bound n).trans_eq (mul_comm _ _))
  linarith

theorem true_entropy : Tendsto entropyRate atTop (𝓝 0) := by
  have ht := (tendsto_pow_log_div_mul_add_atTop 2 (-2) 1 (by norm_num)).comp
      (show Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop from
        tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)
  have he : Tendsto (fun n : ℕ => log ((n:ℝ)+1) / (2*n) / log 2) atTop (𝓝 0) := by
    simpa [Function.comp_def, mul_add, add_assoc] using ht.div_const (log 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun n => (bounds n).1) (fun n => (bounds n).2)
end Codes.Pools
