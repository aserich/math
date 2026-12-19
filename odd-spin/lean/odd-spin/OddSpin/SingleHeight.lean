module
public import OddSpin.SmallMarkLimit

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # The response of an experiment with just one nontrivial cut -/
open Real Heat Set Moment OneStep
variable {ms : List ℝ} {a m r t : ℝ} {k : ℕ} {T : Shape}

def signal (m r : ℝ) : Mark [m] := delay 0 (revealAt m [] r)

lemma signal_pair (hm : m ∈ Ioo (0:ℝ) 1) (hr : |r| ≤ 1) (ht : t ∈ Ico (0:ℝ) 1) :
    pair (vec (signal m r)) t = if m ≤ t then r^2 else 0 := by
  have h : Allowed ([m]++[1]) := by
    intro j hj
    simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl <;> first | exact hm.2.le | exact le_rfl
  change twice (delay 0 (revealAt m [] r)) t = _
  rw [delay_twice zero_le_one _ (reveal_mean _ _ hr) _ h,ite_eq_left ht.1,
    reveal_twice h hr ht.2]

def beacon (m a : ℝ) (q : Coeff) := signal m (smallPol a (stepSize a q))

lemma beacon_close (hm : m ∈ Ioo (0:ℝ) 1) (ha : Tiny a) (q : Coeff) :
    ∀ᵐ t ∂Replica.unit,
      |pair (vec (beacon m a q)) t - Replica.plateau m q.val t| ≤ 2*a^2 := by
  have hn : ∀ᵐ t ∂Replica.unit, t ≠ m := by unfold Replica.unit; exact Measure.ae_ne _ _
  filter_upwards [inside_unit,hn] with t ht he
  rw [beacon,signal_pair hm (smallPol_abs ha (stepSize_small ha q)) ht,Replica.plateau]
  rcases lt_or_gt_of_ne he with h|h
  · rw [ite_eq_right h.not_ge,ite_eq_right h.not_gt]
    simp; positivity
  rw [ite_eq_left h.le,ite_eq_left h]
  exact smallPol_gap ha q

lemma beacon_eq (ha : Tiny a) (m : ℝ) (q : Coeff) :
    packet ha (beacon m a q) = Law.point (signPair m [] (stepSize a q)) := by
  have he : a*smallPol a (stepSize a q) = tanh (stepSize a q) :=
    mul_div_cancel₀ _ ha.1.ne'
  have hr := smallPol_abs ha (stepSize_small ha q)
  apply packet_eq
  · rw [plus,beacon,signal,encode_delay,encode_reveal _ _ _ hr he]
  rw [minus,beacon,signal,encode_delay,reveal_flip ha.abs hr he]

lemma point_copies (ms : List ℝ) (m : ℝ) (x : Hier ms) (n : ℕ) :
    copies (m::ms) (Law.point x) n = Law.point (copies ms x n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copies,ih,fuse_node,copies]
    apply Law.eq (by simp) (by simp)
    intro f; simp

def cloud (m h : ℝ) (n : ℕ) : Hier [m] :=
  (signsLaw h n).map (fun z => exponential z (n*offset h))

lemma beacon_cloud (ha : Tiny a) (m q : Coeff) (n : ℕ) :
    copiesOf ha (beacon m a q) n = Law.point (cloud m (stepSize a q) n) := by
  have he (j : ℕ) : (Rises.push m q .nil).chain a j 0 0 = cloud m (stepSize a q) j := by
    simp [Rises.chain,cloud]
  have h₁ : cloud m (stepSize a q) 1 = signPair m [] (stepSize a q) := by
    simp [cloud,signPair,constantExp]
  rw [copiesOf,beacon_eq,point_copies,←h₁,←he 1,Rises.chain_copies,he n]

lemma exp_mean (x b : ℝ) : spinMean (exponential x b) = tanh x := by
  simp only [spinMean,exponential,exp_sub,←sub_div,←add_div,div_div_div_cancel_right₀
    (exp_pos b).ne']
  rw [tanh_eq_sinh_div_cosh,sinh_eq,cosh_eq,div_div_div_cancel_right₀ (by norm_num : (2:ℝ)≠0)]

def act (m h : ℝ) (n j : ℕ) :=
  walk h (Heat.obs m j) n 0 / walk h (Heat.obs m 0) n 0

lemma cloud_moment (m h : ℝ) (n j : ℕ) :
    (weighted (X:=Weight) (cloud m h n) m (price [])).avg (fun w => spinMean w^j) =
      act m h n j := by
  let b := n*offset h
  have he (j : ℕ) (z : ℝ) : exp (m*price [] (exponential z b))*spinMean (exponential z b)^j =
      exp (-(m*b))*Heat.obs m j z := by
    rw [exponential_cost,exp_mean,Heat.obs,tiltWeight,rpow_def_of_pos (cosh_pos _),
      ←mul_assoc,←exp_add]; ring_nf
  have hf (z : ℝ) : exp (m*price [] (exponential z b)) = exp (-(m*b))*Heat.obs m 0 z := by
    simpa using he 0 z
  rw [weighted_eq,norm,cloud,Law.map_avg,Law.map_avg,signsLaw_avg,signsLaw_avg]
  simp only [show n*offset h=b from rfl,he]
  simp only [hf,walk_mul]
  rw [mul_div_mul_left _ _ (exp_pos _).ne']; rfl



def treeProduct (m : ℝ) (f : ℕ → ℝ) (k : ℕ) (T : Shape) :=
  ∏ A ∈ parts T m (Finset.range k), f A.card

lemma one_level_response (m : ℝ) (X : Hier [m]) (hk : 0<k) (ht : Good k T) :
    moment (posterior (ms:=[m]) (Law.point X)) sign k T = treeProduct m
      (fun j => (weighted (X:=Weight) X m (price [])).avg (fun w => spinMean w^j)) k T := by
  rw [posterior_moment _ hk ht.1,Law.point_avg,moment,post,test,treeProduct]
  apply Finset.prod_congr rfl
  intro A ha
  have hs := (range_small k).sub (part_sub ha)
  rw [kids_node,Law.map_avg]
  apply Law.congr
  intro i
  rw [thermal_test _ ht hs,post,post_mean]

theorem beacon_response (ha : Tiny a) (m q : Coeff) (n : ℕ) (hk : 0<k) (ht : Good k T) :
    moment (posterior (copiesOf ha (beacon m a q) n)) sign k T =
      treeProduct m (act m (stepSize a q) n) k T := by
  rw [beacon_cloud,one_level_response m _ hk ht]
  simp_rw [cloud_moment]

end
end OddSpin.Layer
