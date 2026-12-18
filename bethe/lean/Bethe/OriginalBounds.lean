module
public import Bethe.Original

@[expose] public section
namespace Bethe.Model
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.GW

open Graph
variable {G : Graph} {W c : ℝ} (M : Model G)

def freeSite (c b : ℝ) := log (exp b+c)
def uncoupled := (∑ i, freeSite M.c (M.b i)) / G.n

theorem free_range (hc : 0 < c) {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) W) :
    freeSite c b ∈ Set.Icc (0:ℝ) (W+log (1+c)) := by
  have he := one_le_exp_iff.mpr hb.1
  refine ⟨log_nonneg (by linarith),?_⟩
  have hm := exp_le_exp.mpr hb.2
  rw [← log_exp W,← log_mul (exp_pos _).ne' (by positivity)]
  exact log_le_log (by positivity) (by nlinarith)

theorem uncoupled_range (hW : M.Marks W) :
    M.uncoupled ∈ Set.Icc (0:ℝ) (W+log (1+M.c)) := by
  have he i := free_range M.hc (b:=M.b i) ⟨M.hb i,hW.2.1 i⟩
  refine ⟨div_nonneg (sum_nonneg fun i _ => (he i).1) G.n_pos.le,?_⟩
  rw [uncoupled,div_le_iff₀ G.n_pos]
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_comm (Fintype.card G.V:ℝ)]
    using sum_le_sum (s:=univ) (fun i _ => (he i).2)

theorem uncoupled_lower : M.uncoupled ≤ M.original := by
  have he : G.Zsub M.c M.b M.w ∅ ≤ G.Z M.c M.b M.w := by
    unfold Zsub Z
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
      weight_nn M.hc M.b M.hw _)
  change (∑ i, log (exp (M.b i)+M.c)) / G.n ≤ _
  rw [← subP_empty M.hc M.b M.w,subP,sum_empty,sub_zero]
  exact div_le_div_of_nonneg_right (log_le_log (Zsub_pos M.hc M.b M.hw _) he) G.n_pos.le

theorem uncoupled_upper (hW : M.Marks W) :
    M.original ≤ M.uncoupled + G.m * W / G.n := by
  have he := P_independent M.hc M.hb M.hw
  have hu : (∑ e, log (1+M.w e)) ≤ G.m * W := by
    simpa only [sum_const,card_univ,nsmul_eq_mul,logWeight] using sum_le_sum (s:=univ) (fun e _ =>
      (logWeight_tariff W |>.band (M.w e) ⟨M.hw e,hW.2.2 e⟩).2)
  rw [P,sub_div] at he
  exact sub_le_iff_le_add.mp (le_trans (sub_le_sub_left
    (div_le_div_of_nonneg_right hu G.n_pos.le) _) he)

theorem original_range (hW : M.Marks W) :
    M.original ∈ Set.Icc (0:ℝ) (W+log (1+M.c)+ G.m * W / G.n) :=
  ⟨(M.uncoupled_range hW).1.trans M.uncoupled_lower,
    (M.uncoupled_upper hW).trans (add_le_add (M.uncoupled_range hW).2 le_rfl)⟩

end
end Bethe.Model
