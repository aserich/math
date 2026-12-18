module
public import UE.BinaryKernel

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {k n m l j : ℕ} {a c b p s y z ε δ : ℝ}

namespace Parity
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]


/-- Tune the allocator at capacity one. Unlike an estimate on rare
events this controls expected cost, including exceptional tables. -/
theorem low_regret (hk : 0 < k) (hc : 0 ≤ c) (he : 0 < ε) :
    ∃ d : Market k, d.b = 1 ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      ∀ {m : ℕ}, (m:ℝ) ≤ c*Fintype.card V →
      (draw V k m).E d.regret ≤ ε*Fintype.card V := by
  let L := sizeBudget k c k
  have hn : 0 ≤ L := by unfold L sizeBudget; positivity
  let g := ε/(1+L)
  have hg : 0 < g := by unfold g; positivity
  have hg' : g*L ≤ ε := by
    have hh : g*(1+L) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [hh,hg]
  obtain ⟨T,hT⟩ := exists_nat_gt (1/(ε*g))
  have hT' : (0:ℝ) < T := lt_of_le_of_lt (by positivity) hT
  let d : Market k := ⟨hk,1,⟨zero_le_one,le_rfl⟩,g,hg,T,by exact_mod_cast hT'⟩
  have hs : 1 + (T:ℝ)*g^2*L ≤ ε*(2*g*T) := by
    linarith only [(div_lt_iff₀ (by positivity)).mp hT,
      mul_le_mul_of_nonneg_left hg' (show 0 ≤ (T:ℝ)*g by positivity)]
  exact ⟨d,rfl,fun hm => d.mean_regret (regular_light _) hc hm hs⟩

def target (d : Market k) (x : Table V m k) :=
  ((Fintype.card V:ℝ) - m + d.bill x)*log 2 + tariff Bit d (Fintype.card V) m

variable [Nonempty V]

theorem shuffled_count (d : Market k) (x : Table V m k) :
    (orbit (d.record x)).E (fun g => count (shuffle x g.val)) ≤ exp (target d x) := by
  let P := fun (_ : Fin m) => (checks k).test ()
  have hc : ∀ i, Charged (P i) 0 :=
    fun i => Or.inl ⟨((checks k).ue _).single,le_rfl⟩
  have hh := orbit_bound x d P (fun _ => 0) hc (fun _ => True) le_rfl (fun z _ => skew_nn z)
  have hi (y : Table V m k) : restricted P (fun _ => True) y = count y := by
    simp only [restricted,keep trivial,one_mul]; rfl
  simp only [hi,zero_pow (show (2:ℕ) ≠ 0 by decide),zero_div,mul_zero,zero_mul,sub_zero,
    sum_const_zero,add_zero] at hh
  refine hh.trans_eq ?_
  unfold target baseline
  rw [show (Fintype.card Bit:ℝ) = 2 by simp [Bit],add_mul]
  
set_option maxHeartbeats 800000 in
theorem tail_charge (d : Market k) (x : Table V m k) :
    (orbit (d.record x)).E (fun g => max 0 (log (count (shuffle x g.val)) - target d x)) ≤ 1 := by
  have hi (y : Table V m k) : max 0 (log (count y)-target d x) ≤ count y / exp (target d x) := by
    rw [← exp_log (count_pos y),log_exp,← exp_sub]
    exact max_le (exp_pos _).le (by linarith only [add_one_le_exp (log (count y)-target d x)])
  refine ((orbit (d.record x)).mono (fun g => hi (shuffle x g.val))).trans ?_
  rw [Dist.div,div_le_iff₀ (exp_pos _),one_mul]
  exact shuffled_count _ _

set_option maxHeartbeats 800000 in
theorem cost_upper {d : Market k} (hd : d.b = 1) (x : Table V m k) (s : ℝ)
    (ht : tariff Bit d (Fintype.card V) m ≤ a) (ha : 0 ≤ a) :
    (orbit (d.record x)).E (fun g => max 0 (cost (shuffle x g.val)-s)) * log 2 ≤
      (|hall 1 x-s|+d.regret x)*log 2 + a + 1 := by
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hb := d.bill_le_hall x
  rw [hd] at hb
  have hi (y : Table V m k) :
      max 0 (cost y-s)*log 2 ≤ (|hall 1 x-s|+d.regret x)*log 2 + a +
        max 0 (log (count y) - target d x) := by
    rcases le_total (cost y-s) 0 with hl|hl
    · rw [max_eq_left hl,zero_mul]
      exact add_nonneg (add_nonneg (mul_nonneg (add_nonneg (abs_nonneg _)
        (d.regret_nn x)) hp.le) ha) (le_max_left ..)
    rw [max_eq_right hl]
    refine le_trans ?_ (add_le_add le_rfl (le_max_right ..))
    unfold cost target
    linarith only [ht,div_mul_cancel₀ (log (count y)) hp.ne',
      mul_le_mul_of_nonneg_right (show d.bill x-s ≤ |hall 1 x-s|+d.regret x by
        linarith only [hb,le_abs_self (hall 1 x-s)]) hp.le]
  rw [← Dist.right]
  refine ((orbit (d.record x)).mono (fun g => hi (shuffle x g.val))).trans ?_
  rw [Dist.add,Dist.const]
  exact add_le_add le_rfl (tail_charge d x)

theorem upper_cost (hk : 3 ≤ k) :
    UpperExcess (k := k) (fun _ _ _ _ _ x => cost x) := by
  intro M c hc hm δ hd
  have hc' : 0 ≤ c+1 := by positivity
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hl := div_pos hd (by norm_num : 0 < (4:ℝ))
  have ht := mul_pos hl hp
  obtain ⟨d,hd',hu⟩ := low_regret (by omega : 0 < k) hc' hl
  filter_upwards [excess_L1 hk hc hm hl,hm.upper (by linarith : c < c+1),
      tariff_small Bit d hc' ht, (size_top.const_mul_atTop ht).eventually (eventually_ge_atTop 1)]
      with n hE hM hs hn
  intro V _ _ _ hv
  have hf : Flat (uniformLaw V) n := hv ▸ flat_unif
  have hM' : (M n:ℝ) ≤ (c+1)*Fintype.card V := by rwa [hv]
  have hL : tariff Bit d (Fintype.card V) (M n) ≤ δ/4 * log 2 * n := by rw [hv]; exact hs hM
  apply le_of_mul_le_mul_right _ hp
  rw [orbit_average d,← Dist.right]
  refine (Dist.mono _ (fun x => cost_upper hd' x (excessLimit k c*n) hL (by positivity))).trans ?_
  rw [Dist.add,Dist.const,Dist.add,Dist.const,Dist.right,Dist.add]
  have hr := hu hM'
  rw [hv] at hr
  have hh := mul_le_mul_of_nonneg_right (add_le_add (hE _ hf) hr) hp.le
  unfold draw at hh ⊢
  linarith only [hh,hn]

end Parity
end
end UE
