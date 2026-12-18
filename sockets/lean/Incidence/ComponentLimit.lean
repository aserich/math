import Incidence.ClosedSets
import Incidence.Blocks
open Real Finset Filter Topology
open scoped Classical symmDiff
noncomputable section
namespace Codes.Pools
variable {n : ℕ}


variable {X : Type}
def Sparse [Fintype X] (p : Selection.Dist X) (e : X → Wiring n) : Prop :=
  ∀ s t : Finset (Fin n), s.card = t.card →
    p.E (fun x => hit (ports s) (ports t) (e x)) ≤ ((n.choose s.card:ℝ)⁻¹)^3

theorem single_sparse (n : ℕ) :
    Sparse (Selection.Dist.uniform (Wiring n)) id := by
  intro s t h
  change (Selection.Dist.uniform (Wiring n)).E (hit (ports s) (ports t)) ≤ _
  rw [single_probability s t h,inv_pow]
  apply inv_anti₀
  · exact pow_pos (by exact_mod_cast Nat.choose_pos (show s.card ≤ n from by
      simpa using s.card_le_univ)) _
  · exact_mod_cast triple n s.card

theorem lift_sparse (n : ℕ) :
    Sparse (Selection.Dist.uniform (Lift n)) lifted :=
  fun s t h => (lift_probability s t h).le

theorem zero_of_size {s t : Finset (Fin n)} (e : Wiring n) (h : s.card ≠ t.card) :
    hit (ports s) (ports t) e = 0 := by
  refine ite_eq_right (fun eq => ?_)
  exact h (by simpa [ports] using congrArg Finset.card eq)

theorem sparse_count [Fintype X] {p : Selection.Dist X} {e : X → Wiring n} (hs : Sparse p e) :
    p.E (fun x => count (e x)) ≤ ∑ j ∈ range (n+1), (n.choose j:ℝ)⁻¹ := by
  let f (s t : Finset (Fin n)) := p.E (fun x => hit (ports s) (ports t) (e x))
  let B (j) := powersetCard j (univ : Finset (Fin n))
  have card j : (B j).card = n.choose j := by simp [B]
  have proj (s : Finset (Fin n)) : (∑ t, f s t) ≤ ((n.choose s.card:ℝ)⁻¹)^2 := by
    have hc : (0:ℝ) < n.choose s.card := by
      exact_mod_cast Nat.choose_pos (show s.card ≤ n by simpa using s.card_le_univ)
    rw [← sum_subset (subset_univ (B s.card)) (f:=f s) (by
      intro t _ ht
      have hh : s.card ≠ t.card := fun h =>
        ht (mem_powersetCard.mpr ⟨subset_univ _,h.symm⟩)
      simp only [f,fun x => zero_of_size (e x) hh,p.const])]
    refine (sum_le_sum (fun t ht => hs s t ((mem_powersetCard.mp ht).2.symm))).trans ?_
    rw [sum_const,nsmul_eq_mul,card,pow_succ,← mul_assoc,mul_comm _ (_ ^ 2),mul_assoc]
    simp [hc.ne']
  simp_rw [count,Fintype.sum_prod_type]
  rw [Selection.Dist.sum]
  simp_rw [Selection.Dist.sum]
  refine (sum_le_sum (fun s _ => proj s)).trans ?_
  have mem (s : Finset (Fin n)) (_ : s ∈ univ) : s.card ∈ range (n+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (by simpa using s.card_le_univ))
  rw [← sum_fiberwise_of_maps_to (g:=fun s => s.card) mem]
  refine sum_le_sum fun j hj => ?_
  have hf : (univ.filter fun s : Finset (Fin n) => s.card = j) = B j := by
    ext; simp [B]
  rw [hf]
  have hc : (0:ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hj))
  trans ∑ _s ∈ B j, ((n.choose j:ℝ)⁻¹)^2
  · exact le_of_eq (sum_congr rfl fun s hs' => by rw [(mem_powersetCard.mp hs').2])
  · rw [sum_const,nsmul_eq_mul,card,sq,← mul_assoc,mul_inv_cancel₀ hc.ne',one_mul]

theorem component_moment (e : Wiring n) : 2*(components e:ℝ) ≤ count e := by
  rw [count_components]
  suffices ∀ c : ℕ, 2*(c:ℝ) ≤ (2:ℝ)^c from this _
  intro c
  induction c with
  | zero => norm_num
  | succ c ih =>
    cases c with
    | zero => norm_num
    | succ k =>
      rw [pow_succ]
      push_cast at *
      linarith [Nat.cast_nonneg (α:=ℝ) k]

theorem expected_components [Fintype X] {p : Selection.Dist X} {e : X → Wiring n} (hs : Sparse p e)
    (hn : 4 ≤ n) : p.E (fun x => (components (e x) : ℝ)) - 1 ≤ allowance n := by
  have he := p.mono (fun x => component_moment (e x))
  rw [Selection.Dist.left] at he
  linarith [(sparse_count hs).trans (middle_cost hn)]


/-- Contracting each check composes two independent bijections.
This applies both to all half-edges together and to one permutation
of each incidence type. -/
theorem contracted {G : Type} [Group G] [Fintype G] (f : G → ℝ) :
    (Selection.Dist.uniform (G × G)).E (fun p => f (p.2 * p.1⁻¹)) =
      (Selection.Dist.uniform G).E f := by
  rw [Selection.Dist.uniform_E,Selection.Dist.uniform_E,Fintype.sum_prod_type]
  have he (x : G) : (∑ y, f (y * x⁻¹)) = ∑ z, f z :=
    Equiv.sum_comp (Equiv.mulRight x⁻¹) f
  simp_rw [he]
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul]
  have hc : (0:ℝ) < Fintype.card G := by positivity
  field_simp

theorem limit_of_sparse {Ω : ℕ → Type} [∀ n, Fintype (Ω n)]
    {p : ∀ n, Selection.Dist (Ω n)} {e : ∀ n, Ω n → Wiring n}
    (hs : ∀ n, Sparse (p n) (e n)) :
    Tendsto (fun n => (p n).E (fun x => conditionalBits (e n x)) / (2*n))
      atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => 2 / (2*(n:ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards with n
    apply div_nonneg _ (by positivity)
    rw [← (p n).const 0]
    refine (p n).mono fun x => ?_
    rw [components_exact]
    exact Nat.cast_nonneg _
  filter_upwards [eventually_ge_atTop 4] with n hn
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp_rw [components_exact]
  have h0 : (4:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (3:ℝ)/n ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  linarith [expected_components (hs n) hn,allowance_le hn]

theorem two_pools :
    Tendsto (fun n => (Selection.Dist.uniform (Wiring n × Wiring n)).E
      (fun p => conditionalBits (p.2 * p.1⁻¹)) / (2*n)) atTop (𝓝 0) := by
  simp_rw [contracted conditionalBits]
  exact limit_of_sparse single_sparse

theorem six_lift :
    Tendsto (fun n => (Selection.Dist.uniform (Lift n × Lift n)).E
      (fun p => conditionalBits (lifted (p.2 * p.1⁻¹))) / (2*n)) atTop (𝓝 0) := by
  have hc (n : ℕ) := contracted (fun f : Lift n => conditionalBits (lifted f))
  simp_rw [hc]
  exact limit_of_sparse lift_sparse
end Codes.Pools
