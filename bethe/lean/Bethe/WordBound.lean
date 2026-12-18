module
public import Bethe.WordEntropy
public import Bethe.LiftLimit

@[expose] public section
namespace Bethe.PaletteCount
noncomputable section
open Real Finset Filter Topology Graph
open scoped Classical
variable {G : Graph} {X : Type} [Fintype X] [DecidableEq X]
variable (M : Model G) (plus : X) {m : ℕ} [NeZero m]
variable {p : G.V → X → ℕ} {r : G.E → X × X → ℕ}

theorem log_bound (hc : M.c = (Fintype.card X:ℝ)-1) (h : Consistent G m p r) :
    (∑ i, (log (vol m (p i))/m + block (p i) (pin plus (M.b i))/m)) +
      ∑ e, (log (vol m (r e))/m + block (r e) (equal (M.w e))/m -
        (log (vol m (p (G.left e)))/m + log (vol m (p (G.right e)))/m))
      ≤ log (G.Z M.c M.b M.w) := by
  have hv i := vol_pos (h.site i)
  have hw e := vol_pos (h.pair e)
  have hf : 0 < (m.factorial:ℝ) := by positivity
  have he e : 0 < payoff m (r e) (equal (M.w e)) := by
    rw [payoff,← h.left e,← h.right e]
    exact div_pos (mul_pos hf (mul_pos (hw e) (exp_pos _))) (mul_pos (hv _) (hv _))
  have hx := prod_pos (s:=univ) (fun i _ => hv i)
  have hy := prod_pos (s:=univ) (fun e _ => he e)
  have hz := Z_pos M.hc M.b M.hw
  have ht := log_le_log (mul_pos hx (mul_pos (exp_pos _) hy)) (type_bound M plus hc h)
  rw [log_mul hx.ne' (by positivity),log_mul (exp_pos _).ne' hy.ne',log_exp,
    log_mul (by positivity) (by positivity),log_pow,log_prod (fun i _ => (hv i).ne'),
    log_prod (fun e _ => (he e).ne'),log_prod (fun _ _ => hf.ne')] at ht
  have eq e : log (payoff m (r e) (equal (M.w e))) =
      log m.factorial + (log (vol m (r e)) + block (r e) (equal (M.w e)) -
        (log (vol m (p (G.left e))) + log (vol m (p (G.right e))))) := by
    rw [payoff,← h.left e,← h.right e,log_div
      (mul_pos hf (mul_pos (hw e) (exp_pos _))).ne' (mul_pos (hv _) (hv _)).ne',
      log_mul hf.ne' (mul_pos (hw e) (exp_pos _)).ne',log_mul (hw e).ne' (exp_pos _).ne',
      log_exp,log_mul (hv _).ne' (hv _).ne',add_sub_assoc]
  simp only [eq,sum_add_distrib] at ht
  simp only [← add_div,← sub_div,← Finset.sum_div]
  rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)),sum_add_distrib]
  linarith only [ht]
end
end Bethe.PaletteCount
