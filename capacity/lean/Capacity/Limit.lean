module

public import Capacity.Region
public import Capacity.Shortening

/-! Blocklength limits and the uniform error interpretation of the
finite certificates. Both modes use the same sparse binary code. -/
@[expose] public section
namespace Capacity
open Filter Finset
open scoped Topology
noncomputable section

namespace MAC

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i,Fintype (X i)]
    {F : Class X} {R : ι → ℝ} {Y : Type} [Fintype Y] [Nonempty Y]

namespace Family
variable (A : Family X)

/-- One channel-factor incidence per visible bit and at most one
unary pin per bit, in addition to the parity incidences. -/
def wireBudget (s : ℕ) :=
  A.edges s + A.rows s + Fintype.card ((A.net s).Loc × (A.U.P.Coord ⊕ A.U.P.Punct))

omit [DecidableEq ι] [∀ i,Fintype (X i)] in
theorem wires (s : ℕ) : A.wireBudget s ≤ A.rows s*35 := by
  have he : Fintype.card A.U.P.Punct ≤ Fintype.card A.U.P.Coord := by
    rw [Layout.card_punct,Layout.card_coord]
    exact sum_le_sum fun _ _ ↦ Nat.le_mul_of_pos_right _ A.U.P.hd
  rw [wireBudget,A.row_degree,Fintype.card_prod,Fintype.card_sum,rows,Fintype.card_prod,mul_add]
  linarith only [Nat.mul_le_mul_left (Fintype.card (A.net s).Loc) he]

end Family

namespace Coupled
variable {D : Coupled X} {d k p : ℕ} {ε : ℝ}

theorem Certified.wires (h : D.Certified F R d k p ε) :
    (D.A.wireBudget D.s:ℝ) ≤ D.size*(35*d * ∑ i,(positive R i + 2)) := by
  have ht := h.sparse
  rw [D.A.row_degree,density] at ht
  push_cast at ht
  refine (Nat.cast_le.mpr (D.A.wires D.s)).trans ?_
  push_cast
  linarith only [ht]

omit [∀ i,Fintype (X i)] in
theorem longer (D : Coupled X) (Y : Type) [Fintype Y] [Nonempty Y] :
    D.size ≤ (D.trained Y).size := D.A.longer D.V Y D.s

end Coupled

def Uniform (F : Class X) (Y : Type) [Fintype Y] [Nonempty Y] (D : ℕ → Coupled X) :=
  ∀ p : ℕ,∀ ε : ℝ,0 < ε → ∀ᶠ n in atTop,
    (∀ W,F W → ((D n).size:ℝ)^p*(D n).failure W ≤ ε) ∧
    ∀ w : Table X Y,F (Ch.table w) →
      (((D n).trained Y).size:ℝ)^p*
        error (Ch.table w) ((D n).trained Y).send ((D n).learn Y) ≤ ε

omit [Fintype ι] [DecidableEq ι] [∀ i,Fintype (X i)] in
private theorem limit {r : ℝ} {f : ℕ → ℝ} (h : ∀ n,|f n-r| ≤ 1/((n:ℝ)+1)) :
    Tendsto f atTop (𝓝 r) := by
  refine Metric.tendsto_nhds.mpr fun ε he ↦ ?_
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).eventually
    (gt_mem_nhds he)] with n hn
  rw [Real.dist_eq]
  exact (h n).trans_lt hn

theorem uniform {d : ℕ} {D : ℕ → Coupled X}
    (h : ∀ n,(D n).Both Y F R d n n (1/((n:ℝ)+1))) : Uniform F Y D := by
  intro p ε he
  filter_upwards [eventually_ge_atTop p,
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).eventually_le_const he] with n hn hr
  have ht : 1 ≤ (D n).size := (D n).A.uses_pos _
  constructor
  · intro W hW
    refine le_trans ?_ (((h n).supplied.reliable W hW).trans hr)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast ht) hn)
      (error_nn W (D n).tx.send ((D n).read W))
  intro w hw
  refine le_trans ?_ (((h n).reliable w hw).trans hr)
  have hc := ht.trans ((D n).longer Y)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast hc) hn)
    (error_nn _ _ _)

/-- The capacity sequence. The signal alphabet of the receiver with
training is fixed. The supplied-table guarantee has no alphabet bound. -/
theorem capacity_sequence [Nonempty ι] (Y : Type) [Fintype Y] [Nonempty Y]
    (h : Shannon F R) :
    ∃ (d : ℕ) (D : ℕ → Coupled X),
      (∀ n,(D n).Both Y F R d n n (1/((n:ℝ)+1))) ∧
      Tendsto (fun n ↦ (D n).size) atTop atTop ∧
      Tendsto (fun n ↦ ((D n).trained Y).size) atTop atTop ∧
      (∀ i,Tendsto (fun n ↦ (D n).tx.rate i) atTop (𝓝 (R i))) ∧
      (∀ i,Tendsto (fun n ↦ ((D n).trained Y).rate i) atTop (𝓝 (R i))) ∧
      Uniform F Y D := by
  obtain ⟨d,D,hD⟩ := both_sequence Y h
  have hg : Tendsto (fun n ↦ (D n).size) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (hD n).supplied.long) tendsto_id
  refine ⟨d,D,hD,hg,tendsto_atTop_mono (fun n ↦ (D n).longer Y) hg,?_,
    fun i ↦ limit fun n ↦ (hD n).rates i,uniform hD⟩
  intro i
  exact limit fun n ↦ by rw [(D n).tx_rate];exact (hD n).supplied.rates i

end MAC
end
end Capacity

