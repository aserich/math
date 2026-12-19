module
public import ModuleSAT.Pressure

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {M N D R : ℕ → ℕ} {u' v' : ℕ → ℝ}
  {f g : Law G → ℝ}
  {H J : AddSubgroup F}

theorem Density.before (h : Density M t) (h' : Density N s) (ht : t < s) :
    ∀ᶠ n in atTop, M n < N n := by
  filter_upwards [h.next.eventually_lt h'.next ht] with n hn
  exact Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right (by positivity)).mp hn)

theorem pressure_slope (w : Marks G F k) (H : AddSubgroup F)
    (h : Density M t) (h' : Density N s) (ht : t < s) (hd : Density D 0) :
    ∃ B : ℕ → ℝ, Tendsto B atTop (𝓝 ((pressure w H s - pressure w H t) / ((s-t) * log 2))) ∧
      ∀ᶠ n in atTop, view w (n+1) (M n) (D n) (miss w H) ≤ B n := by
  have hp := mul_pos (sub_pos.mpr ht) log2_pos
  refine ⟨_, ((pressure_limit w H h' hd).sub (pressure_limit w H h hd)).div
    ((h'.next.sub h.next).mul_const (log 2)) hp.ne',?_⟩
  filter_upwards [h.before h' ht] with n hn
  rw [Pi.div_apply,← sub_div,← sub_div,div_mul_eq_mul_div,div_div_div_cancel_right₀ (by positivity),
    le_div_iff₀ (mul_pos (sub_pos.mpr (Nat.cast_lt.mpr hn)) log2_pos),mul_comm]
  exact pinnedDeficit_steps w H (D n) hn.le

theorem flat_test (w : Marks G F k) (H : AddSubgroup F) (h : Density M t)
    (hd : Density D 0) (ht : t < s) (hz : pressure w H s = 0) :
    Vanishes (fun n => view w (n+1) (M n) (D n) (miss w H)) := by
  have he := le_antisymm ((pressure_mono w H h.nonneg ht.le).trans_eq hz)
    (pressure_nn w H h.nonneg)
  obtain ⟨B,hB,hu⟩ := pressure_slope w H h (count_density (h.nonneg.trans ht.le)) ht hd
  rw [hz,he,sub_zero,zero_div] at hB
  exact squeeze_zero' (Eventually.of_forall fun _ => view_miss_nn _ _ _ _) hu hB

omit [Finite G] [Finite F] in
theorem deficit_rate (H : AddSubgroup F) (Z : Batch G F k n m) :
    deficit H Z / n = m / (n:ℝ) * hsize H + normalized Z - normalized (reduced H Z) := by
  rw [deficit,loss,sub_div,add_div,div_mul_eq_mul_div];rfl

theorem deficit_tail (w : Marks G F k) (H : AddSubgroup F) (h : Density M t)
    (hp : a < pressure w H t) :
    Vanishes (fun n => chance (draws w (n+1) (M n)) (fun Z => deficit H Z / (n+1:ℝ) ≤ a)) := by
  let ε := (pressure w H t-a)/4
  have he : 0 < ε := by dsimp [ε];linarith
  have hb := (h.next.mul_const (hsize H)).eventually_const_lt
    (show t * hsize H - ε < t * hsize H by linarith)
  apply ((raw_limit w h he).add (raw_limit (quotientLaw w H) h he)).bound
  filter_upwards [hb] with n hn
  rw [abs_of_nonneg (chance_nn _ _),← quotient_draws,chance_image]
  refine le_trans (chance_mono _ ?_) (chance_pair _ _ _)
  intro Z hZ
  by_contra! hbad
  have hu := abs_lt.mp (lt_of_not_ge hbad.1)
  have hv := abs_lt.mp (lt_of_not_ge hbad.2)
  rw [← Nat.cast_succ,deficit_rate,Nat.cast_succ] at hZ
  have hh : pressure w H t = a + 4*ε := by dsimp [ε];ring
  unfold pressure at hh
  linarith

end
end ModuleSAT

