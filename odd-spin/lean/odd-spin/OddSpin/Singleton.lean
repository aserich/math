module
public import OddSpin.StrictCost

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # One clause determines all the Mark moments -/
open OneStep
variable {ms : List ℝ} {n : ℕ} {T : Shape} {a : ℝ} {S : Team}

lemma thermal_test (x : Spin [1]) (h : Good n T) (hs : smallSet n S) :
    test x T S (fun _ => sign) = pol x ^ S.card := by
  have hc := covers h.toValid le_rfl hs
  rw [test]
  calc
    _ = ∏ A ∈ parts T 1 S, ∏ _ ∈ A, pol x := by
      refine Finset.prod_congr rfl fun A ha => ?_
      obtain ⟨i,hi⟩ := hc.ne A ha
      have he : A={i} := by
        ext j; rw [Finset.mem_singleton]
        exact ⟨fun hj => by_contra fun hh =>
          (h.lt j (hs j (hc.sub A ha hj)) i (hs i (hc.sub A ha hi)) hh).not_ge
            (parts_mem h.toValid ha hj hi),by rintro rfl; exact hi⟩
      rw [he,Finset.prod_singleton]
      simp only [test,Finset.prod_singleton]; rfl
    _ = _ := by rw [hc.prod (fun _ => pol x),Finset.prod_const]

lemma post_mean (w : Weight) : pol (thermal w) = spinMean w := by
  rw [pol,mean,thermal_avg,spinMean]
  simp [mean,sign,sub_eq_add_neg]

lemma costs_zero (h : |a| < 1) (ms : List ℝ) (x : Trial ms) :
    price ms (fuse ms (unit ms) (encode h ms x)) = 0 := by
  induction ms with
  | nil =>
    change Real.log (Kernel.mass _) = _
    simp [unit,encode,field,Kernel.mass,fuse, show 1+a*pol x+(1-a*pol x)=2 by ring]
  | cons m ms ih =>
    rw [price,unit_node,encode,fuse_node]
    simp only [free,norm,Law.bind₂_avg,Law.point_avg,Law.map_avg,ih,mul_zero,Real.exp_zero,
      Law.const,Real.log_one,zero_div,ite_self]

lemma mark_power (h : |a|<1) (hm : Allowed ms) (x : Trial ms) (ht : Good n T)
    (hs : smallSet n S) :
    test (post ms (fuse ms (unit ms) (encode h ms x))) T S (fun _ => sign) =
      a^S.card * test x T S (fun _ => sign) := by
  induction ms generalizing S with
  | nil =>
    rw [thermal_test _ ht hs,thermal_test _ ht hs]
    change pol (thermal _) ^ _ = _
    rw [post_mean]
    simp [spinMean,fuse,unit,encode,field,show 1+a*pol x+(1-a*pol x)=2 by ring,
      show 1+a*pol x-(1-a*pol x)=2*(a*pol x) by ring,mul_pow]
  | cons m ms ih =>
    have hc := covers ht.toValid hm.head hs
    have hb : ∏ A ∈ parts T m S, a^A.card = a^S.card := by
      simpa only [Finset.prod_const] using hc.prod (fun _ => a)
    rw [post,unit_node,encode,fuse_node]
    change _ = _ * test (ms:=m::(ms++[1])) x T S _
    rw [test,test,←hb,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun A hA => ?_)
    simp only [kids_node,Law.map_avg,weighted_eq,Law.bind₂_avg,Law.point_avg,costs_zero,mul_zero,
      Real.exp_zero,one_mul,norm,Law.const,div_one,ih hm.tail _ (hs.sub (hc.sub _ hA)),Law.scale]
    rfl

lemma lone (ha : Tiny a) (ho : ordered ms) (x : Mark ms) (i : ℕ)
    (ht : Good (degree i) T) :
    moment (posterior (extend (unit (0::ms)) (packet ha x))) sign (degree i) T =
    a^(degree i) * moment x sign (degree i) T := by
  have hk : 0 < degree i := by unfold degree; omega
  have hu : Allowed (0::ms) := by
    intro u hv
    exact (levels_of_ordered ho).ok u (by simpa [mesh] using
      (show u ∈ (0::ms) ++ [1] from List.mem_append_left _ hv))
  have he {b : ℝ} (h : |b| < 1) :
      moment (posterior (extend (unit (0::ms)) (encode h (0::ms) x))) sign (degree i) T =
        b^degree i * moment x sign (degree i) T := by
    simpa only [Finset.card_range] using! mark_power h hu x ht (range_small _)
  have hp := he ha.abs
  have hn := he (b:=-a) (by rw [abs_neg]; exact ha.abs)
  rw [show (-a)^degree i = a^degree i by simp [degree,pow_mul]] at hn
  have h₁ : moment (posterior (extend (unit (0::ms)) (packet ha x))) sign (degree i) T =
    (moment (posterior (extend (unit (0::ms)) (plus ha x))) sign (degree i) T +
      moment (posterior (extend (unit (0::ms)) (minus ha x))) sign (degree i) T)/2 := by
    simp only [posterior_moment _ hk ht.toValid,extend,fuse_node,Law.bind₂_avg,packet_avg,
      div_eq_inv_mul,Law.scale,Law.add]
  rw [h₁,plus,minus,hp,hn]; ring


end
end OddSpin.Layer
