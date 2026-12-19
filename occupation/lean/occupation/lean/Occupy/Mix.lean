module
public import Occupy.Residue

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}

variable [NeZero d]

theorem res_avg (r s m : ℕ) (u : ℝ) (z : ZMod d) :
    ∑ y : ZMod d, res r s m u (z-y) = 1 :=
  ((Equiv.subLeft z).sum_comp (res r s m u)).trans (res_sum r s m d u)

theorem res_contract (h : ∀ i : ZMod d, x ≤ res r s m t i)
    (g : ∀ i : ZMod d, res r s n t i ≤ y) (z : ZMod d) :
    res r s (m+n) t z ≤ (1-d*x)*y + x := by
  rw [res_convolution]
  calc
    _ ≤ ∑ i : ZMod d, ((res r s m t i - x) * y + x * res r s n t (z-i)) := by
        apply sum_le_sum
        intro i _
        linarith only [mul_le_mul_of_nonneg_left (g (z-i)) (sub_nonneg.mpr (h i))]
    _ = _ := by
      rw [sum_add_distrib,← sum_mul,← mul_sum,res_avg,sum_sub_distrib,res_sum]
      simp [ZMod.card]

theorem res_window (hr : 0 < r) (hs : 0 < s) (d : ℕ) [NeZero d] (ht : 0 < t) :
    ∃ n : ℕ, ∀ i : ZMod d, res r s n 0 i < 1 / d + t := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ (res r s d 0 : ZMod d → ℝ) univ_nonempty
  let a := res r s d 0 i
  have ha : 0 < a := res_pos hr hs _ _
  have hh : ∀ j : ZMod d, a ≤ res r s d 0 j := fun j => hi j (mem_univ _)
  have he := sum_le_sum (s:=univ) (fun j _ => hh j)
  rw [res_sum] at he
  simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul] at he
  have hd : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  let q := 1 - d*a
  have hq : 0 ≤ q := sub_nonneg.mpr he
  have hq' : q < 1 := sub_lt_self _ (mul_pos hd ha)
  have h (m : ℕ) (z : ZMod d) : res r s (d*m) 0 z ≤ 1 / d + q^m := by
    induction m generalizing z with
    | zero =>
      rw [pow_zero]
      have g := single_le_sum (s:=univ)
        (fun j _ => res_nn r s (d*0) 0 j) (mem_univ z)
      rw [res_sum] at g
      exact g.trans (le_add_of_nonneg_left (by positivity))
    | succ m ih =>
      rw [Nat.mul_succ,Nat.add_comm]
      refine (res_contract hh ih z).trans_eq ?_
      rw [pow_succ]
      change q * _ + _ = _
      nth_rw 1 [mul_add]
      have eq : q * (1/(d:ℝ)) + a = 1/d := by
        unfold q
        field_simp
        ring
      linarith
  obtain ⟨m,hm⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').eventually
    (gt_mem_nhds ht)).exists
  exact ⟨d*m, fun z => (h m z).trans_lt (by gcongr)⟩

/-- Only one finite block must mix strictly at the untilted law. All longer
    walks inherit its bound, uniformly in a neighborhood of zero tilt. -/
theorem res_uniform (hr : 0 < r) (hs : 0 < s) (d : ℕ) [NeZero d] (ht : 0 < t) :
    ∃ N : ℕ, ∃ η > 0, ∀ n ≥ N, ∀ u : ℝ, |u| ≤ η → ∀ i : ZMod d,
      res r s n u i ≤ 1 / d + t := by
  obtain ⟨N,hN⟩ := res_window hr hs d ht
  have hx : ∀ᶠ u in 𝓝 (0:ℝ), ∀ z : ZMod d, res r s N u z ≤ 1 / d + t :=
    Filter.eventually_all.mpr fun z =>
      ((res_cont r s N z).continuousAt.eventually (gt_mem_nhds (hN z))).mono
        fun _ h => le_of_lt h
  obtain ⟨η,hη,h⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hx
  refine ⟨N,η,hη,?_⟩
  intro n hn u hu i
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm]
  simpa using res_contract (m:=m) (fun j => res_nn r s m u j)
    (h (show u ∈ Metric.closedBall (0:ℝ) η by simpa [Real.dist_eq] using hu)) i
end
end Occupy
