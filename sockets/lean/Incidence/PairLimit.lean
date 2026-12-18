module
public import Incidence.PairCombinations

@[expose] public section
open Selection Finset Filter Topology Real Sockets
open scoped Classical
noncomputable section
namespace Codes.Simple.ParallelPairs

variable {Y : Type} {n k d m j : ℕ} {tag : Fin k → Y}
  {v : Fin k → Fin d} {w : Fin k → Fin m}


theorem unused_limit (j : ℕ) :
    Tendsto (fun n : ℕ => ((n-j : ℕ):ℝ) / n) atTop (𝓝 1) := by
  have hh : Tendsto (fun n : ℕ => (j:ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine (show Tendsto (fun n : ℕ => 1 - (j:ℝ)/n) atTop (𝓝 1) by
    simpa using hh.const_sub 1).congr' ?_
  filter_upwards [eventually_ge_atTop j,eventually_gt_atTop 0] with n he hn
  rw [Nat.cast_sub he,sub_div,div_self (by positivity : (n:ℝ) ≠ 0)]

theorem rates (k j : ℕ) :
    Tendsto (fun n => lowerCoef k n j) atTop (𝓝 1) ∧
    Tendsto (fun n => upperCoef n j) atTop (𝓝 1) ∧
    Tendsto (fun n => overlapRate k n j) atTop (𝓝 0) := by
  refine ⟨?_,?_,?_⟩
  · have h := (unused_limit j).mul (unused_limit (j*k))
    simp only [one_mul] at h
    refine h.congr (fun n => ?_)
    rw [lowerCoef,leftRate,div_mul_div_comm,sq,mul_div_assoc]
  · have h := ((unused_limit (j+1)).inv₀ (by simp)).pow 2
    simp only [inv_one,one_pow] at h
    exact h.congr fun n => by simp [upperCoef,rightRate,Nat.sub_sub,div_pow];rw [sq,mul_div_assoc]
  · have h : Tendsto (fun n : ℕ => (k:ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine (show Tendsto (fun n : ℕ => ((k:ℝ)/n) / (((n-j:ℕ):ℝ) / n)) atTop (𝓝 0) by
      simpa using! h.div (unused_limit j) (by simp)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [div_div_div_cancel_right₀ (by positivity)]
    rfl

variable [DecidableEq Y] (tag v w)

/-- Convergence of unordered distinct-pair moments. In particular
the contribution of lists reusing a source site tends to zero. -/
theorem moment (j : ℕ) :
    let a := intensitySum tag v w
    Tendsto (fun n => freshTotal tag v w n j) atTop (𝓝 (a^j / (j.factorial:ℝ))) ∧
    Tendsto (fun n => total tag v w n j) atTop (𝓝 (a^j / (j.factorial:ℝ))) := by
  intro a
  induction j with
  | zero =>
    simp [freshTotal,total,regularMass,show ∀ n : ℕ, regular (∅ : Finset (Occ n w)) by
      simp [regular],weight]
  | succ j ih =>
    obtain ⟨hl,hu,ho⟩ := rates k j
    let l (n : ℕ) := lowerCoef k n j * a * freshTotal tag v w n j / (j+1:ℝ)
    let u (n : ℕ) := (upperCoef n j * a * total tag v w n j +
      j * (Fintype.card (Ports w) : ℝ) *
        oldCharge k n j (total tag v w n j) (freshTotal tag v w n j)) / (j+1:ℝ)
    let z := a^j.succ / (j.succ.factorial:ℝ)
    have he : a * (a^j / (j.factorial:ℝ)) / (j+1:ℝ) = z := by
      unfold z;rw [pow_succ,Nat.factorial_succ]
      push_cast
      rw [mul_comm (j+1:ℝ),div_mul_eq_div_div,← mul_div_assoc,mul_comm (a^j)]
    have h1 : Tendsto l atTop (𝓝 z) := by
      simpa only [one_mul,he,l] using ((hl.mul_const a).mul ih.1).div_const (j+1:ℝ)
    have h2 : Tendsto u atTop (𝓝 z) := by
      have hh := ((hu.mul_const a).mul ih.2).add (((ih.2.sub ih.1).add
        (ho.mul ih.1)).const_mul (j * (Fintype.card (Ports w) : ℝ)))
      simpa only [one_mul,sub_self,zero_mul,mul_zero,add_zero,he,u,oldCharge] using
        hh.div_const (j+1:ℝ)
    have hl' : l ≤ᶠ[atTop] fun n => freshTotal tag v w n j.succ := by
      filter_upwards [eventually_gt_atTop (j+1)] with n hn
      unfold l
      rw [div_le_iff₀ (by positivity),mul_comm _ (j+1:ℝ)]
      exact fresh_bound tag v w hn
    have hu' : (fun n => total tag v w n j.succ) ≤ᶠ[atTop] u := by
      filter_upwards [eventually_gt_atTop (j+1)] with n hn
      unfold u
      rw [le_div_iff₀ (by positivity),mul_comm _ (j+1:ℝ)]
      exact total_bound tag v w hn
    have hle : (fun n => freshTotal tag v w n j.succ) ≤ᶠ[atTop] fun n =>
        total tag v w n j.succ := Eventually.of_forall fun _ => (smaller _ _ _ _ _).2
    exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 hl' (hle.trans hu'),
      tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 (hl'.trans hle) hu'⟩
end Codes.Simple.ParallelPairs
