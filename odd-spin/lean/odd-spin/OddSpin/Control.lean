module

public import OddSpin.Joint

@[expose] public section
open Real Filter Topology Set
namespace OddSpin.Heat
noncomputable section

/-!
# Stability of the value and the feedback

The value estimate is 1/2-Lipschitz in the integral of the coefficient
error. For its gradient we use the differentiated equation and an
integrating factor. The constants do not depend on the number of steps.
-/

lemma single {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {t x y u d : ℝ}
    (dt : HasDerivAt (fun s => f s x) u t)
    (dx : ∀ z, HasDerivAt (f t) (g z) z) (dxx : HasDerivAt g d x)
    (r : ℝ) (hr : |r| ≤ 1) (e : u+d/2+r*g x ≤ 0) :
    supersolution (fun s z _ => f s z) t x y := by
  refine ⟨u,g x,0,d,r,0,⟨dt,dx _,hasDerivAt_const _ _,fun z => g (x+z),fun z => ?_,?_⟩,
    hr,by simp,by simpa using e⟩
  · simpa only [Function.comp_def,mul_one] using! (dx (x+z)).comp z
      ((hasDerivAt_id' z).const_add x)
  have h := dxx
  rw [show x = x+0 by simp] at h
  simpa only [Function.comp_def,mul_one] using! h.comp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_add x)

namespace Leaf

variable {b C : ℝ} (l k : Leaf) (m n : Coeff)

def delta (m n : Coeff) := |m.val-n.val|

lemma delta_symm : delta m n = delta n m := abs_sub_comm _ _

lemma delta_nn : 0 ≤ delta m n := abs_nonneg _

def diffF (b C t x : ℝ) :=
  (l.path m b t).F x - (k.path n b t).F x + C + (b-t)*delta m n/2

lemma supF {t : ℝ} (ht : t < b) (x y : ℝ) :
    supersolution (fun t z _ => diffF l k m n b C t z) t x y := by
  let L := l.path m b t
  let K := k.path n b t
  refine single (g := fun z => L.u z - K.u z)
    ((((l.path_F m b ht x).sub (k.path_F n b ht x)).add_const C).add
      ((((hasDerivAt_id' t).const_sub b).mul_const (delta m n)).div_const 2))
    (fun z => (((L.dF z).sub (K.dF z)).add_const C).add_const _)
    ((L.du x).sub (K.du x)) _ (Joint.grad (m:=m) L K x x) ?_
  have hz : (n.val-m.val) * K.u x^2 ≤ delta m n := by
    refine (le_abs_self _).trans (abs_scale ?_ ?_)
    · exact le_of_eq (abs_sub_comm _ _)
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (K.bu _)
  change - (L.v x + m.val*L.u x^2)/2 - - (K.v x + n.val*K.u x^2)/2 +
    -1*delta m n/2 + (L.v x-K.v x)/2 + (m.val*(L.u x+K.u x)/2)*(L.u x-K.u x) ≤ 0
  linarith

lemma value_side (hb : 0 ≤ b) (hf : ∀ x, k.F x - l.F x ≤ C) (x : ℝ) :
    (k.step n b).F x - (l.step m b).F x ≤ C+b*delta m n/2 := by
  have hc : Cts (fun t z _ => diffF l k m n b C t z) := by
    unfold Cts diffF
    have h1 := l.cont_path m b (continuous_fst (Y:=ℝ × ℝ) (X:=ℝ)) continuous_snd.fst
    have h2 := k.cont_path n b (continuous_fst (Y:=ℝ × ℝ) (X:=ℝ)) continuous_snd.fst
    exact ((h1.sub h2).add continuous_const).add (by fun_prop)
  have hg := bound_of_lip hb hc fun t _ z w => by
    have h1 := (le_abs_self _).trans ((l.path m b t).lip 0 z)
    have h2 := (le_abs_self _).trans ((k.path n b t).lip z 0)
    simp only [zero_sub,abs_neg,sub_zero] at h1 h2
    unfold diffF
    linarith [abs_nonneg w]
  have h := comparison hc hg (fun t ht z w _ => supF l k m n ht.2 z w)
    (fun z _ => by simp only [diffF,path_end,sub_self,zero_mul,zero_div,add_zero]; linarith [hf z])
    0 ⟨le_rfl,hb⟩ x 0
  simp only [diffF,path,sub_zero] at h
  linarith

theorem value_bound (hb : 0 ≤ b) (hf : ∀ x, |l.F x - k.F x| ≤ C) (x : ℝ) :
    |(l.step m b).F x - (k.step n b).F x| ≤ C+b*delta m n/2 := by
  rw [abs_sub_le_iff]
  exact ⟨by rw [delta_symm]; exact value_side k l n m hb (fun z => (abs_le.mp (hf z)).2) x,
    value_side l k m n hb (fun z => by linarith [(abs_le.mp (hf z)).1]) x⟩

def diffu (b C t x : ℝ) :=
  exp (t-b)*((l.path m b t).u x - (k.path n b t).u x) + C + (b-t)*delta m n

lemma supu {t : ℝ} (ht : t < b) (hC : 0 ≤ C) (x y : ℝ)
    (hn : diffu l k m n b C t x < 0) :
    supersolution (fun t z _ => diffu l k m n b C t z) t x y := by
  let L := l.path m b t
  let K := k.path n b t
  have he : 0 < exp (t-b) := exp_pos _
  have hd : L.u x - K.u x ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ he
    unfold diffu at hn
    change exp (t-b)*(L.u x-K.u x) + C + (b-t)*delta m n < 0 at hn
    linarith [mul_nonneg (sub_nonneg.mpr ht.le) (delta_nn m n)]
  have h1 : |m.val| ≤ 1 := by rw [abs_of_nonneg m.property.1]; exact m.property.2
  have h2 : |n.val| ≤ 1 := by rw [abs_of_nonneg n.property.1]; exact n.property.2
  have h3 : (1-n.val*K.v x)*(L.u x-K.u x) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr ((le_abs_self _).trans (abs_factor h2 (K.av x)))) hd
  have h4 : exp (t-b)*((n.val-m.val)*L.u x*K.v x) ≤ delta m n := by
    rw [mul_comm]
    apply (le_abs_self _).trans
    exact abs_scale (abs_scale (abs_scale (le_of_eq (abs_sub_comm _ _)) (L.bu _)) (K.av _))
      ((abs_of_pos he).trans_le (exp_le_one_iff.mpr (by linarith)))
  refine single (g := fun z => exp (t-b)*(L.v z - K.v z))
    ((((((hasDerivAt_id' t).sub_const b).exp).mul
      ((l.path_u m b ht x).sub (k.path_u n b ht x))).add_const C).add
        (((hasDerivAt_id' t).const_sub b).mul_const (delta m n)))
    (fun z => ((((L.du z).sub (K.du z)).const_mul _).add_const C).add_const _)
    (((L.dv x).sub (K.dv x)).const_mul _) _ (abs_factor h1 (L.bu x)) ?_
  simp only [Pi.sub_apply]
  change exp (t-b)*1*(L.u x - K.u x) + exp (t-b)*
    (- (L.w x+2*m.val*L.u x*L.v x)/2 - - (K.w x+2*n.val*K.u x*K.v x)/2) +
    -1*delta m n + exp (t-b)*(L.w x-K.w x)/2 + m.val*L.u x*(exp (t-b)*(L.v x-K.v x)) ≤ 0
  linarith only [h4,mul_nonpos_of_nonneg_of_nonpos he.le h3]

lemma feedback_side (hb : 0 ≤ b) (hC : 0 ≤ C)
    (hf : ∀ x, k.u x - l.u x ≤ C) (x : ℝ) :
    (k.step n b).u x - (l.step m b).u x ≤ exp b*(C+b*delta m n) := by
  have hc : Cts (fun t z _ => diffu l k m n b C t z) := by
    unfold Cts diffu
    have h1 := l.cont_control m b (continuous_fst (Y:=ℝ × ℝ) (X:=ℝ)) continuous_snd.fst
    have h2 := k.cont_control n b (continuous_fst (Y:=ℝ × ℝ) (X:=ℝ)) continuous_snd.fst
    exact (((by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => exp (p.1-b)).mul
      (h1.sub h2)).add continuous_const).add (by fun_prop)
  have hg : GrowthBound 0 b (fun t z _ => diffu l k m n b C t z) := by
    refine ⟨2,fun t ht z w => ?_⟩
    have hu := abs_sub (l.path m b t |>.u z) (k.path n b t |>.u z)
    have hu' := hu.trans (add_le_add ((l.path m b t).bu _) ((k.path n b t).bu _))
    have h := (abs_le.mp (abs_scale hu'
      ((abs_of_pos (exp_pos (t-b))).trans_le (exp_le_one_iff.mpr (sub_nonpos.mpr ht.2))))).1
    unfold diffu
    linarith [abs_nonneg z,abs_nonneg w,mul_nonneg (sub_nonneg.mpr ht.2) (delta_nn m n)]
  have h := comparison hc hg (fun t ht z w => supu l k m n ht.2 hC z w)
    (fun z _ => by simp only [diffu,path_end,sub_self,zero_mul,exp_zero,one_mul,add_zero]; linarith [hf z])
    0 ⟨le_rfl,hb⟩ x 0
  simp only [diffu,path,sub_zero,zero_sub,exp_neg] at h
  apply (inv_mul_le_iff₀ (exp_pos b)).mp
  linarith

theorem feedback_bound (hb : 0 ≤ b) (hf : ∀ x, |l.u x - k.u x| ≤ C) (x : ℝ) :
    |(l.step m b).u x - (k.step n b).u x| ≤ exp b*(C+b*delta m n) := by
  have hc := (abs_nonneg _).trans (hf 0)
  rw [abs_sub_le_iff]
  exact ⟨by rw [delta_symm]; exact feedback_side k l n m hb hc (fun z => (abs_le.mp (hf z)).2) x,
    feedback_side l k m n hb hc (fun z => by linarith [(abs_le.mp (hf z)).1]) x⟩

end Leaf
end
end OddSpin.Heat
