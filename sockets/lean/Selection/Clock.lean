module
public import Selection.Shift

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L : Rate Q} {R : Rate (Config Q n)}
variable {q : Dist (Config Q n)} {ρ : Trial (Config Q n)} {v : Q → ℝ}
variable {K : Rate Q} {N m d : ℕ} {h δ s : ℝ}
variable {J : Type} [Fintype J] {V : J → Q → ℝ} {ε T : ℝ} {μ ν : Trial Q}

theorem eventual_sqrt_bound (c : ℝ) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, c * √(n:ℝ) ≤ n * a := by
  have h := (Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop (c / a))
  filter_upwards [h] with n hn
  change c / a ≤ √(n:ℝ) at hn
  have hx := mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mp hn) (sqrt_nonneg (n:ℝ))
  rw [mul_right_comm _ a,← sq,sq_sqrt (Nat.cast_nonneg n)] at hx
  exact hx

theorem grid_combine [NeZero n] [NeZero m] {d f : ℕ → ℝ} (hs : 0 < s)
    (hf : ∀ i, f i ∈ Set.Icc 0 C) (hD : D ≤ s*n*δ)
    (hc : 2*C / m ≤ δ)
    (h : ∀ i < m*n, s*n*d i ≤ D + 2*(s*n)*(f (i+n)-f i)) :
    grid (m*n) d ≤ 2*δ := by
  have hu := grid_le h
  rw [grid_left,grid_add,grid_const,grid_left] at hu
  have hv := grid_shift_bound (m*n) n hf
  rw [Nat.cast_mul,mul_comm (m:ℝ),mul_div_mul_left _ _ (cast_pos n).ne'] at hv
  have hw : 2 * grid (m*n) (fun i => f (i+n)-f i) ≤ δ := by
    refine (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rwa [← mul_div_assoc]
  have hsn := mul_pos hs (cast_pos n)
  apply le_of_mul_le_mul_left _ hsn
  linarith [mul_le_mul_of_nonneg_left hw hsn.le]

theorem Mesh.probe_deviation [NeZero m] [NeZero n] (g : Mesh V a b ε)
    (H : Window W a b) (l : Marked L a b) (hl : mass L ≤ M) (ht : t ∈ Set.Icc 0 T)
    (hh : 0 < h) (p : Dist Q)
    (hC : ∀ x ∈ Set.Icc 0 b, phi x ≤ C) (hc : 2*C / m ≤ δ)
    (hD : 2 * shiftCoeff k a b T M h (netRate V) * √n ≤ (h/m)*n*δ) (j : J) :
    grid (m*n) (fun i => scoreDev (states p n W t L (netRate V) (m*n) h i) (V j)) ≤ 2*δ := by
  let R := full n W t L
  let D := fun i => pinned R (netRate V) (m*n) h i
  let f := fun i => probe (pooled p (update (iid p n) (D i))) (V j)
  have k' := g.marked H.pos.le H.one
  have u := ((Marked.single H.pos.le H.one (g.mem j)).sites_marked n).toValid
  have hs := div_pos hh (cast_pos m)
  refine grid_combine (f := f) hs (fun i => probe_range (H.nn_box (g.mem j)) _ hC) hD hc ?_
  intro i hi
  have r : Valid (D i) b := pinned_valid (full_valid l.toValid H.bound ht.1)
    k'.toValid H.high hh.le _ _
  obtain ⟨U,hu,he⟩ := g.shift H j hh.le m n i R
  have ho : Below (update (iid p n) (D i + (h/m) • sites n (point (V j))))
      (update (iid p n) (D (i+n))) := by
    unfold D
    rw [he]
    exact (r.plus (u.scale hs.le)).below_add hu _
  exact (site_dev_bound r u hs.le _ p ho).trans (add_le_add
    (shift_errors H l hl k' ht hh.le i hi p (g.mem j)) le_rfl)

theorem Mesh.net_deviation [NeZero m] [NeZero n] (g : Mesh V a b ε)
    (H : Window W a b) (l : Marked L a b) (hl : mass L ≤ M) (ht : t ∈ Set.Icc 0 T)
    (hh : 0 < h) (p : Dist Q)
    (hC : ∀ x ∈ Set.Icc 0 b, phi x ≤ C) (hc : 2*C / m ≤ δ)
    (hD : 2 * shiftCoeff k a b T M h (netRate V) * √n ≤ (h/m)*n*δ) :
    grid (m*n) (fun i => netDev V (states p n W t L (netRate V) (m*n) h i)) ≤
      Fintype.card J * (2*δ) := by
  rw [show (fun i => netDev V (states p n W t L (netRate V) (m*n) h i)) =
    fun i => ∑ j, scoreDev (states p n W t L (netRate V) (m*n) h i) (V j) from rfl,
    grid_sum _ _ (fun i j => scoreDev (states p n W t L (netRate V) (m*n) h i) (V j))]
  exact (sum_le_sum fun j _ => g.probe_deviation H l hl ht hh p hC hc hD j).trans_eq
    (by simp)

theorem Mesh.uniform_deviation (g : Mesh V a b ε) (H : Window W a b) (p : Dist Q)
    (T M : ℝ) (hh : 0 < h) (hδ : 0 < δ) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (t : ℝ) (L : Rate Q),
      Marked L a b → mass L ≤ M → t ∈ Set.Icc 0 T →
      grid (m*n) (fun i => netDev V (states p n W t L (netRate V) (m*n) h i)) ≤ δ := by
  let r := δ / (2 * Fintype.card J + 1)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨C,hC,hc⟩ := phi_cap b
  obtain ⟨m,hm⟩ := exists_nat_gt (2*C / r)
  have hm' := lt_trans (div_pos (mul_pos (by norm_num) hC) hr) hm
  have hmp : (0:ℝ) < m := hm'
  have hm0 : m ≠ 0 := (Nat.cast_pos.mp hmp).ne'
  let : NeZero m := ⟨hm0⟩
  have hm1 : 2*C / (m:ℝ) ≤ r := by
    rw [div_le_iff₀ hmp,mul_comm r]
    exact (div_le_iff₀ hr).mp hm.le
  refine ⟨m,hm0,?_⟩
  filter_upwards [eventual_sqrt_bound (2 * shiftCoeff k a b T M h (netRate V))
    (mul_pos (div_pos hh hmp) hr)] with n hn
  intro _ t L l hl ht
  rw [← mul_assoc,mul_comm (n:ℝ)] at hn
  refine (g.net_deviation H l hl ht hh p hc hm1 hn).trans ?_
  have he : r * (2 * Fintype.card J + 1) = δ := div_mul_cancel₀ _ (by positivity)
  linarith

end
end Selection

