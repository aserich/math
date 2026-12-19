module
public import OddSpin.SamplingLaw

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Literal
noncomputable section
open OddSpin.Tree OddSpin.OneStep OddSpin.Layer Set


variable {Ω S Ω' S' : Type} [MeasurableSpace Ω] [MeasurableSpace S]
  [MeasurableSpace Ω'] [MeasurableSpace S']
  {Y : Base Ω' S'} {X : Base Ω S} {t : Tilt Ω S}
  {n : ℕ}

lemma toss_mult (x q : Fin n → ℝ) (g : ℝ → ℝ) :
    toss x q (fun y => g (∏ i, y i)) =
      mix (∏ i, q i) (g (∏ i, x i)) (g (-(∏ i, x i))) := by
  rw [←product_mix]
  unfold toss
  refine Finset.sum_congr rfl fun e _ => congrArg (OneStep.weight q e * ·) ?_
  have h : |∏ i, sign (e i)| = 1 := by simp [Finset.abs_prod]
  dsimp
  rw [Finset.prod_mul_distrib]
  rcases eq_or_eq_neg_of_abs_eq (h.trans (abs_one (α:=ℝ)).symm) with h|h <;>
    rw [h] <;> simp [mix] <;> ring

def Samples.block (R : Samples Y X t) (k : ℕ) :
    Samples (group Y k) (group X k) (grouped t k) where
  root w := R.root ∘ w
  law_root := preserve_vec (fun _ : Fin k => R.law_root)
  law_leaf := by
    rintro w g hg ⟨C,hC⟩
    have he := R.independent w (fun _ => false) (g:=fun x => g (∏ i, x i)) (by fun_prop)
      (fun x hx => hC _ (prod_bounded hx))
    simp_rw [toss_mult] at he
    simpa only [inputs,factorsAt,sign,orient,one_mul,OneStep.group,grouped,seeds] using he

variable {a m : ℝ}

lemma Samples.bond (R : Samples Y X t) (h : OneStep.Small a m)
    (w : Ω') (r : Bool) :
    (∫ y, (1 + sign r * a * Y.spin w y)^m ∂Y.inner) =
      edgePower X t a m (sign r) (R.root w) := by
  have he := R.signed w r (g:=fun x => (1+a*x)^m) (by fun_prop)
    ⟨2,fun x hx => by
      have hb := edge_rpow h (h.scaled hx)
      exact abs_le.mpr ⟨by linarith [hb.1],hb.2⟩⟩
  have ht (x : ℝ) : 1 + a*(sign r*x) = 1 + sign r*a*x := by ring
  simpa only [edgePower,edgePair,ht,mul_neg,←sub_eq_add_neg] using he

end
end OddSpin.Literal
