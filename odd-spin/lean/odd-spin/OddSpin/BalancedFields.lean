module
public import OddSpin.Fan

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Spin reversal within each conditional law

Averaging a final array with its reversal would not kill all odd blocks.
Here the reset is at the child level, separately for every root.
-/
open Set Moment OneStep
variable {a m : ℝ} {T : Shape} {n : ℕ}

def added (ha : Tiny a) (b : Bool) (x : Val) :=
  field ha.abs (polarized (sign b*x.val))

lemma added_up (ha : Tiny a) (b : Bool) (x : Val) :
    (added ha b x).up = 1+a*(sign b*x.val) := by
  simp only [added,field,polarized_pol (spin_bd _ _)]
lemma added_dn (ha : Tiny a) (b : Bool) (x : Val) :
    (added ha b x).dn = 1-a*(sign b*x.val) := by
  simp only [added,field,polarized_pol (spin_bd _ _)]

def spray (ha : Tiny a) (q : Law Val) := pairSign.bind₂ q (added ha)

lemma spray_pos (ha : Tiny a) (m : ℝ) (q : Law Val) :
    encode ha.abs [m] (node m (arms q)) = spray ha q := by
  rw [encode,kids_node]
  apply Law.eq (by simp) (by simp [spray])
  intro g
  simp only [Law.map_avg,spray,arms,Law.bind₂_avg,encode,added]

lemma spray_flip (ha : Tiny a) (m : ℝ) (q : Law Val) :
    Kernel.flip [m] (spray ha q) = spray ha q := by
  rw [flip_node]
  have hf (b : Bool) (x : Val) : Kernel.flip [] (added ha b x) = added ha (!b) x := by
    simp only [added,field,Kernel.flip,polarized_pol (spin_bd _ _)]
    cases b <;> simp only [Bool.not_false,Bool.not_true,sign] <;> ring_nf
  apply Law.eq (by simp) (by simp [spray])
  intro g
  simp only [Law.map_avg,spray,Law.bind₂_avg,pairSign,coin_avg,hf,Bool.not_false,Bool.not_true]
  ring

lemma packet_fan (ha : Tiny a) (m : ℝ) (P : Plan) :
    packet ha (fan m P) = P.map (spray ha) := by
  rw [packet,fan,kids_node]
  apply Law.eq (by simp) (by simp)
  intro g
  simp only [Law.bind₂_avg,Law.map_avg,coin_avg,Bool.false_eq_true,ite_true,ite_false,
    spray_pos ha m,encode_flip ha.abs,spray_flip ha m]
  ring

lemma copies_congr (ha : Tiny a) (m : ℝ) (P : Plan) (n : ℕ) {f g : Hier [m] → ℝ}
    (h : ∀ X, Kernel.flip [m] X = X → f X = g X) :
    (copiesOf ha (fan m P) n).avg f = (copiesOf ha (fan m P) n).avg g := by
  unfold copiesOf
  rw [packet_fan]
  induction n generalizing f g with
  | zero =>
    rw [copies,unit_node,Law.point_avg,Law.point_avg]
    exact h _ (flip_unit _)
  | succ n ih =>
    rw [copies,fuse_node,Law.bind₂_avg,Law.bind₂_avg]
    apply ih
    intro W hW
    simp only [Law.map_avg]
    apply Law.congr
    intro i
    apply h
    rw [flip_fuse,hW,spray_flip]

def posteriorLaw (m : ℝ) (X : Law Weight) : Child :=
  toPM ((weighted X m (price [])).map (fun w => (⟨spinMean w,abs_le.mp (spin_interior w).le⟩ : Val)))

lemma odd_cancel {X : Law Weight} (h : Kernel.flip [m] X = X) {j : ℕ} (hj : Odd j) :
    (weighted X m (price [])).avg (fun w => spinMean w ^ j) = 0 := by
  rw [weighted_eq]
  let g (w : Weight) := Real.exp (m * price [] w)*spinMean w ^ j
  have he (w : Weight) : g (Kernel.flip [] w) = -g w := by
    have hh : spinMean (Kernel.flip [] w) = -spinMean w := by
      simp only [spinMean,Kernel.flip]; ring
    have heq : price [] (Kernel.flip [] w) = price [] w := by
      simp [price,Kernel.flip,Kernel.mass,add_comm]
    unfold g
    rw [hh,heq,hj.neg_pow,mul_neg]
  have hg := congrArg (fun y : Law Weight => y.avg g) h
  simp only [flip_node,Law.map_avg,he] at hg
  simp only [Law.avg,mul_neg,Finset.sum_neg_distrib] at hg
  rw [show X.avg g = 0 by unfold Law.avg; linarith,zero_div]

lemma post_product (X : Law Weight) (h : Kernel.flip [m] X = X) (hn : 0<n) (ht : Good n T) :
    moment (post [m] X) sign n T =
      treeProduct m (signedMoment (posteriorLaw m X)) n T := by
  have he := one_level_response m X hn ht
  rw [posterior_moment _ hn ht.1,Law.point_avg] at he
  rw [he,treeProduct,treeProduct]
  apply Finset.prod_congr rfl
  intro A _
  rw [signedMoment]
  split_ifs with hj
  · rw [scalar,posteriorLaw,toPM_int,Law.map_avg]
  exact odd_cancel h (Nat.not_even_iff_odd.mp hj)



lemma level_post (ha : Tiny a) (hm : m≤1) (P : Plan) (n : ℕ) :
    OneLevel (forestCut m) m (vec (posterior (copiesOf ha (fan m P) n))) := by
  let z := toPM ((copiesOf ha (fan m P) n).map (posteriorLaw m))
  apply same_level _ (sym_level m z)
  apply same_of_at (vec_cube _) (sym_cube _ _)
  intro i
  rw [raw_dist (vec_cube _) (sym_cube _ _)]
  apply integral_eq_zero_of_ae
  filter_upwards [good_ae _,read_sym hm z i] with T ht h
  have hn : 0<degree i := by unfold degree;omega
  rw [vec,coord_raw _ _ _ ht.1,posterior_moment _ hn ht.1,h]
  unfold z
  rw [toPM_int,Law.map_avg,copies_congr ha m P n (fun W h => post_product W h hn ht),
    sub_self,abs_zero]
  rfl

theorem level_response {c : ℝ} (hc : 0≤c) (ha : Tiny a) (hm : m ∈ Ioo (0:ℝ) 1)
    {x : Box forest} (hx : x ∈ domain) {z : Directing} (he : Same (symmetric m z) x) :
    OneLevel (forestCut m) m (R c a x) := by
  obtain ⟨P,hP⟩ := approximate_direct z
  let u := fun n => fanRecord hm (P n)
  have ht := (solution_graph hc ha hx).out_limit (u:=u) hc ((fan_limit hP hm).same he)
  apply level_limit (fun n => ((u n).out_mem c ha).1) (mark hc ha hx).1 ht
  intro n
  exact level_mean _ (fun j => level_post ha hm.2.le (P n) j)

end
end OddSpin.Layer
