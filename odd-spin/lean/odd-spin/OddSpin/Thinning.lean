module
public import OddSpin.OrderCounts
public import OddSpin.GapFormula

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Thinning a mixture at the root
Only a scalar observable of the final list is needed, so this
identity applies to both log values and prescribed-tree moments. -/
open Set ProbabilityTheory
open Join (Counts Rates rates pn pn₂ bySize)
open scoped NNReal
variable {ms : List ℝ} {a b c t : ℝ} {X : Type}

def blend (ht : t ∈ Ioo (0:ℝ) 1) (P Q : Law X) : Law X :=
  (coin (1-t) t (sub_pos.mpr ht.2) ht.1 true false).bind₂ (P.raw Q Prod.mk)
    fun i z => if i then z.1 else z.2

lemma blend_avg (ht : t ∈ Ioo (0:ℝ) 1) (P Q : Law X) (f : X → ℝ) :
    (blend ht P Q).avg f = (1-t)*P.avg f + t*Q.avg f := by
  rw [blend, Law.bind₂_avg,coin_avg]
  simp [Law.raw_avg]

def mixture (ht : t ∈ Ioo (0:ℝ) 1) (y z : Mark ms) : Mark ms :=
  node 0 (blend ht (kids (ms:=ms++[1]) y) (kids (ms:=ms++[1]) z))

lemma mixture_avg (ha : Tiny a) (ht : t ∈ Ioo (0:ℝ) 1)
    (y z : Mark ms) (f : Hier ms → ℝ) :
    (packet ha (mixture ht y z)).avg f =
      (1-t)*(packet ha y).avg f + t*(packet ha z).avg f := by
  simp only [packet_avg,plus,minus,encode,Law.map_avg,mixture,kids_node,blend_avg]
  ring

lemma pn_zero (d : ℝ≥0) (ht : t ∈ Icc (0:ℝ) 1) :
    pn₂ (rates d t) 0 = pn d 0 := by
  simp only [pn₂,pn,poissonMeasure_real_singleton,Prod.fst_zero,Prod.snd_zero,pow_zero,
    mul_one,Nat.factorial_zero,Nat.cast_one,div_one,← Real.exp_add,←neg_add,Join.rates_masses d ht]

lemma layers (ha : Tiny a) (ht : t ∈ Ioo (0:ℝ) 1)
    (y z : Mark ms) (d : ℝ≥0) (f : Hier ms → ℝ) (k : ℕ) :
    bySize (rates d t) (fun n => (bags ha ha y z n).avg f) k =
      pn d k * (copiesOf ha (mixture ht y z) k).avg f := by
  induction k generalizing f with
  | zero =>
    have he : bags ha ha y z 0 = copiesOf ha (mixture ht y z) 0 := bundle_empty .. 
    rw [bySize]
    simp only [Finset.Nat.antidiagonal_zero,Finset.sum_singleton,
      show ((0,0) : Counts) = 0 from rfl,he,pn_zero d (Ioo_subset_Icc_self ht)]
  | succ k ih =>
    apply mul_left_cancel₀ (by positivity : (k+1:ℝ) ≠ 0)
    have h₁ (n : Counts) : (bags ha ha y z (n+Join.left)).avg f =
        (bags ha ha y z n).avg (fun x => (packet ha y).avg fun v => f (fuse ms x v)) := by
      rw [bags_next,extend,fuse_node,Law.bind₂_avg]
    have h₂ (n : Counts) : (bags ha ha y z (n+Join.right)).avg f =
        (bags ha ha y z n).avg (fun x => (packet ha z).avg fun v => f (fuse ms x v)) := by
      rw [bags_next',extend,fuse_node,Law.bind₂_avg]
    rw [Join.size_step,←mul_assoc (k+1:ℝ),Join.pn_succ]
    have hs : copiesOf ha (mixture ht y z) (k+1) =
        extend (copiesOf ha (mixture ht y z) k) (packet ha (mixture ht y z)) := rfl
    simp only [h₁,h₂,ih,hs,extend,fuse_node,Law.bind₂_avg,mixture_avg,Law.add,Law.scale]
    simp only [rates,NNReal.coe_mul,Real.coe_toNNReal _ ht.1.le,
      Real.coe_toNNReal _ (sub_nonneg.mpr ht.2.le)]
    ring

lemma thinner (ha : Tiny a) (ht : t ∈ Ioo (0:ℝ) 1)
    (y z : Mark ms) (d : ℝ≥0) (f : Hier ms → ℝ)
    (hf : Integrable (fun n => (bags ha ha y z n).avg f) (Join.law (rates d t))) :
    (∫ n, (bags ha ha y z n).avg f ∂Join.law (rates d t)) =
      ∫ n, (copiesOf ha (mixture ht y z) n).avg f ∂poissonMeasure d := by
  rw [integral_poissonMeasure]
  apply (Join.size_sum hf).tsum_eq.symm.trans
  apply tsum_congr
  intro i
  rw [layers, pn,poissonMeasure_real_singleton,smul_eq_mul]


end
end OddSpin.Layer
