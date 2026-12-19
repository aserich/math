module
public import ModuleSAT.Crowded

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F : Type} [AddCommGroup G] [AddCommGroup F] [Fintype G] [Fintype F]
  {k : ℕ} {p : Dist (G →+ F)} {q : Dist F} {w : Marks G F k} {n m h l j v : ℕ}
  {A B C : Instance G F k n m} {S T R : Finset (Fin m)} {r : Fin m}
  {J L : Finset (Finset (Fin m))} {V : Finset (Fin n)} {a b t u ε δ : ℝ}
  {M N : ℕ → ℕ} {u' v' : ℕ → ℝ} {c : ℝ}

def treeScale (l n : ℕ) := ((n:ℝ)+1)^(1 - 1/(l:ℝ))

def Window (M : ℕ → ℕ) (l : ℕ) (c : ℝ) :=
  Tendsto (fun n => (M n:ℝ) / treeScale l n) atTop (𝓝 c)

theorem scale_pos (l n : ℕ) : 0 < treeScale l n := rpow_pos_of_pos (by positivity) _

theorem dimension_grows : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

theorem scale_grows (hl : 2 ≤ l) : Tendsto (treeScale l) atTop atTop := by
  have hh : (1:ℝ) < l := by exact_mod_cast (show 1 < l by omega)
  exact (tendsto_rpow_atTop (sub_pos.mpr ((div_lt_one (by linarith)).mpr hh))).comp dimension_grows

theorem scale_eq (hl : 1 ≤ l) (n : ℕ) :
    treeScale l n ^ l = (n+1:ℝ)^(l-1) := by
  have hh : (l:ℝ) ≠ 0 := by positivity
  rw [treeScale,← rpow_mul_natCast (by positivity),sub_mul,one_mul,one_div,
    inv_mul_cancel₀ hh,← rpow_natCast,Nat.cast_sub hl,Nat.cast_one]

theorem Window.nn (hc : Window M l c) : 0 ≤ c :=
  ge_of_tendsto hc (Eventually.of_forall fun _ => div_nonneg (by positivity) (scale_pos _ _).le)

theorem Window.powers (hc : Window M l c) (hl : 1 ≤ l) :
    Tendsto (fun n => (M n:ℝ)^l / (n+1:ℝ)^(l-1)) atTop (𝓝 (c^l)) := by
  unfold Window at hc
  simpa only [div_pow,scale_eq hl] using hc.pow l

theorem Window.sparse (hc : Window M l c) (hl : 1 ≤ l) : Density M 0 := by
  have hv := (tendsto_rpow_neg_atTop (show 0 < 1 / (l:ℝ) by positivity)).comp dimension_grows
  have ht := ((show Tendsto _ _ _ from hc).mul hv).mul
    (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop (tendsto_natCast_atTop_atTop
      (R := ℝ)) |>.const_add 1)
  simp only [mul_zero,zero_mul,Function.comp_apply] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  change (M n:ℝ) / treeScale l n * (n+1:ℝ)^(-(1/(l:ℝ))) * (1+1/(n:ℝ)) =
    (M n:ℝ) / n
  rw [treeScale,rpow_sub (by positivity),rpow_one,rpow_neg (by positivity)]
  have he := rpow_pos_of_pos (show (0:ℝ) < n+1 by positivity) (1/(l:ℝ))
  field_simp

theorem window_floor (hl : 2 ≤ l) (hc : 0 < c) :
    Window (fun n => ⌊c * treeScale l n⌋₊) l c := by
  have hh := (tendsto_nat_floor_div_atTop.comp ((scale_grows hl).const_mul_atTop hc)).mul_const c
  rw [one_mul] at hh
  exact hh.congr' (Eventually.of_forall fun n => by
    simp only [Function.comp_apply]
    have := scale_pos l n
    field_simp)

end
end ModuleSAT

