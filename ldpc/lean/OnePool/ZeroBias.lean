module
public import OnePool.Secants

@[expose] public section
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
noncomputable section
namespace Codes.Density

local notation "o₀" => pureLaw fair

theorem unary_message (u : Belief) : send 0 u = OnePool.soft 1 := by
  rw [send,message_soft (mem_univ _)]
  have he : (univ : Finset (Fin (0+1))).erase 0 = ∅ := by decide
  funext f
  simp only [he,prediction,prod_empty]
  exact (inputs_mean _).const _

theorem diag_kernel (j : ℕ) (u : Belief) : kernel j u u = checkCost (j+1) u := by
  exact (kernel_series j u u).unique ((cost_series (j+1) u).congr_fun fun i => by
    rw [pow_succ]; ring)

theorem kernel_ct (j : ℕ) (u : Belief) : Continuous (kernel j u) :=
  av_ct (varying_gain (G:=fun _ => send j u) (send_chan j u).fixed continuous_id)

theorem scaled_kernel (j : ℕ) (u p : Belief) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    kernel j (chord fair o₀ u s) p = s^j * kernel j u p := by
  refine (kernel_series _ _ _).unique (((kernel_series j u p).mul_left (s^j)).congr_fun
    fun i => ?_)
  rw [moment_chord _ _ _ hs,moment_zero,mul_zero,zero_add,mul_pow]
  ring

theorem scaled_cost (j : ℕ) (u : Belief) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    checkCost j (chord fair o₀ u s) = s^j * checkCost j u := by
  refine (cost_series j _).unique (((cost_series j u).mul_left (s^j)).congr_fun
    fun i => ?_)
  rw [moment_chord _ _ _ hs,moment_zero,mul_zero,zero_add,mul_pow]
  ring

def scaled (j m : ℕ) (u p : Belief) (s : ℝ) :=
  if j = 0 then 0 else
    s^(j-m) * (kernel j u p - s * (j/(j+1:ℝ)) * checkCost (j+1) u)

theorem scaled_eq (j m : ℕ) (u p : Belief) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hj : 0 < j → m ≤ j) :
    let y := chord fair o₀ u s
    kernel j y p - kernel j o₀ p - j/(j+1:ℝ) * (checkCost (j+1) y - checkCost (j+1) o₀) =
      s^m * scaled j m u p s := by
  dsimp only
  have he := scaled_kernel j u p (s:=0) (by simp)
  have hc := scaled_cost (j+1) u (s:=0) (by simp)
  rw [chord_left] at he hc
  rw [he,hc,scaled_kernel _ _ _ hs,scaled_cost _ _ hs,scaled,zero_pow (Nat.succ_ne_zero _)]
  split
  · subst j; simp
  · rename_i hj0
    rw [zero_pow hj0]
    have hh := hj (by omega)
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hh,pow_succ]
    ring

namespace Scheme
variable {A R : Type} [Fintype A] [Fintype R]
variable (P : Scheme A R) (L : A → Rate Bool)

def Smallest (m : ℕ) := 0 < m ∧ (∃ r, 0 < P.ρ r ∧ P.j r = m) ∧
  ∀ r, 0 < P.ρ r → 0 < P.j r → m ≤ P.j r

theorem smallest_exists (h : ∃ r, 0 < P.ρ r ∧ 0 < P.j r) : ∃ m, P.Smallest m := by
  classical
  have he : ∃ m, 0 < m ∧ ∃ r, 0 < P.ρ r ∧ P.j r = m := by
    obtain ⟨r,hp,hj⟩ := h
    exact ⟨_,hj,r,hp,rfl⟩
  exact ⟨_,(Nat.find_spec he).1,(Nat.find_spec he).2,
    fun r hr hj => Nat.find_min' he ⟨hj,r,hr,rfl⟩⟩

def leading (m : ℕ) (u : Belief) :=
  P.mean * P.ρ.E (fun r => if P.j r = m then checkCost (P.j r+1) u else 0)

theorem leading_pos {m : ℕ} (hm : P.Smallest m) {u : Belief} (hu : u ≠ o₀) :
    0 < P.leading m u := by
  obtain ⟨r,hr,hj⟩ := hm.2.1
  refine mul_pos P.mean_pos (sum_pos' (fun i _ =>
    mul_nonneg (P.ρ.nn i) (ite_nonneg (checkCost_pos hu _).le le_rfl))
      ⟨r,mem_univ _,mul_pos hr ?_⟩)
  simpa only [hj,↓reduceIte] using checkCost_pos hu (m+1)


/-- The order and coefficient at the completely uninformative law.
Here m is the least positive check *excess*, not the least degree. -/
theorem zero_bias_expansion (hL : ∀ a, Chan (L a) 2) {m : ℕ} (hm : P.Smallest m) :
    let u := P.B L o₀
    Tendsto (fun s : ℝ => (P.J L (chord fair o₀ u s) - P.J L o₀) / s^m)
      (𝓝[>] 0) (𝓝 (P.leading m u)) := by
  let u := P.B L o₀
  let p := fun s => P.hybrid L o₀ (chord fair o₀ u s)
  let F := fun s => P.mean * P.ρ.E (fun r => scaled (P.j r) m u (p s) s)
  have hc : ContinuousOn p (Set.Icc (0:ℝ) 1) := by
    have hc' := (P.hybrid_ct L hL).comp ((continuous_const (y:=o₀)).prodMk (continuous_id (X:=Belief)))
    have hh := hc'.comp_continuousOn (chord_ct fair o₀ u)
    simp only [Function.comp_def,id_eq] at hh
    exact hh
  have hf : ContinuousOn F (Set.Icc (0:ℝ) 1) := by
    refine continuousOn_const.mul ?_
    simp only [Selection.Dist.E]
    refine continuousOn_finsetSum _ fun r _ => continuousOn_const.mul ?_
    by_cases hj : P.j r = 0
    · simp [scaled,hj,continuousOn_const]
    simp only [scaled,hj,↓reduceIte]
    exact (continuousOn_id.pow _).mul (((kernel_ct _ _).comp_continuousOn hc).sub
      ((continuousOn_id.mul continuousOn_const).mul continuousOn_const))
  have h0 : F 0 = P.leading m u := by
    have hp : p 0 = u := by simp [p,P.hybrid_diag,u]
    refine congrArg (P.mean * ·) (sum_congr rfl fun r _ => ?_)
    by_cases hr : P.ρ r = 0
    · simp only [hr,zero_mul]
    apply congrArg (P.ρ r * ·)
    by_cases hj : P.j r = m
    · simp [hp,scaled,hj,hm.1.ne',diag_kernel]
    by_cases hj' : P.j r = 0
    · simp [scaled,hm.1.ne,hj']
    have hlt : m < P.j r :=
      lt_of_le_of_ne (hm.2.2 _ (lt_of_le_of_ne (P.ρ.nn _) (Ne.symm hr))
        (Nat.pos_of_ne_zero hj')) (Ne.symm hj)
    simp [scaled,hj,hj',zero_pow (Nat.sub_pos_of_lt hlt).ne']
  have ht := (hf 0 (by simp)).tendsto.mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝[Set.Icc 0 1] 0 from
      le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (by
        filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs using ⟨hs.1.le,hs.2⟩)))
  rw [h0] at ht
  apply ht.congr'
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
  have he : P.J L (chord fair o₀ u s) - P.J L o₀ = s^m * F s := by
    rw [P.J_diff L hL]
    unfold F
    rw [mul_left_comm,← P.ρ.left _ (s^m)]
    refine congrArg (P.mean * ·) (sum_congr rfl fun r _ => ?_)
    by_cases hr : P.ρ r = 0
    · simp only [hr,zero_mul]
    exact congrArg (P.ρ r * ·) (scaled_eq _ _ u (p s) ⟨hs.1.le,hs.2⟩
      (hm.2.2 _ (lt_of_le_of_ne (P.ρ.nn _) (Ne.symm hr))))
  exact (eq_div_iff (pow_ne_zero m hs.1.ne')).mpr ((mul_comm _ _).trans he.symm)

end Scheme
end Codes.Density
