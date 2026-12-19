module

public import OddSpin.Window

@[expose] public section
open Real Filter Topology Set
namespace OddSpin.Heat.Window
noncomputable section

/-! # The overlap along the Gaussian feedback and its first variation -/

variable (W : Window)

def Γ (t : ℝ) := W.E t (fun z => (W.P t).u z ^ 2)
def Γ' (t : ℝ) := W.E t (fun z => (W.P t).v z ^ 2)

lemma Γ_cont : Continuous W.Γ :=
  W.E_cont (W.l.family_u W.m W.b).sq

lemma Γ'_cont : Continuous W.Γ' :=
  W.E_cont (W.l.family_v W.m W.b).sq

lemma Γ_nonneg (t : ℝ) : 0 ≤ W.Γ t :=
  div_nonneg (by
    apply MeasureTheory.integral_nonneg
    intro z
    apply mul_nonneg (W.pos _).le
    apply MeasureTheory.integral_nonneg
    exact fun _ => mul_nonneg (W.w_pos _ _).le (sq_nonneg _)) W.Z_pos.le

lemma Γ_bound {t : ℝ} (ht : t ∈ Icc W.a W.b) : |W.Γ t| ≤ 1 :=
  W.bound ht ((W.P t).egu.pow 2) fun x => by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ((W.P t).bu x)

lemma Γ'_bound {t : ℝ} (ht : t ∈ Icc W.a W.b) : |W.Γ' t| ≤ 1 :=
  W.bound ht ((W.P t).egv.pow 2) fun x => by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ((W.P t).av x)

theorem overlap {t : ℝ} (ht : t ∈ Ioo W.a W.b) :
    HasDerivAt W.Γ (W.Γ' t) t := by
  let X := W.l.field W.m W.b
  have he : W.drift (X.prod X) t = (fun z => (W.P t).v z ^ 2) := by
    ext z
    unfold drift
    rw [Test.gen_prod]
    simp only [Test.gen,X,Leaf.field,P,Test.prod]
    ring
  have h := W.derivative (X.prod X) le_rfl ht.1 ht.2
  rw [he] at h
  unfold Γ
  simp only [Γ',pow_two,Test.prod,X,Leaf.field,P] at h ⊢
  exact h

lemma shift_bound {w u v A B D : ℝ} {h m n : Coeff}
    (hw : |w| ≤ 1) (hv : |v| ≤ 1)
    (hu : |u-w| ≤ A) (hv' : |v-w| ≤ B) (hd : |u-v| ≤ D) :
    |-(m.val*u^2 - n.val*v^2)/2 + h.val*w*(u-v) + (m.val-n.val)/2*w^2| ≤
      (Leaf.delta h m + (A+B)/2)*D + Leaf.delta m n*B := by
  have h1 : |(h.val-m.val)*w| ≤ Leaf.delta h m := Leaf.abs_scale le_rfl hw
  have h2 : |m.val*((u-w)+(v-w))/2| ≤ (A+B)/2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),mul_comm]
    exact div_le_div_of_nonneg_right (Leaf.abs_scale
      ((abs_add_le _ _).trans (add_le_add hu hv')) (by rw [abs_of_nonneg m.property.1]; exact m.property.2))
      (by norm_num)
  have h3 : |(m.val-n.val)*((v+w)/2)| ≤ Leaf.delta m n :=
    Leaf.abs_scale le_rfl (by
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith [abs_add_le v w])
  rw [show -(m.val*u^2 - n.val*v^2)/2 + h.val*w*(u-v) + (m.val-n.val)/2*w^2 =
    ((h.val-m.val)*w-m.val*((u-w)+(v-w))/2)*(u-v) - (m.val-n.val)*((v+w)/2)*(v-w) by ring]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul ((abs_sub _ _).trans (add_le_add h1 h2)) hd (abs_nonneg _)
      (add_nonneg ((abs_nonneg _).trans h1) ((abs_nonneg _).trans h2))
  rw [abs_mul]
  exact mul_le_mul h3 hv' (abs_nonneg _) (Leaf.delta_nn _ _)

variable {b t A B D : ℝ} (l k : Leaf) (m n : Coeff)

def remainder (b t : ℝ) :=
  W.drift ((l.site m b).diff (k.site n b)) t

lemma diff_deriv (hb : b ≤ W.b) (ha : W.a < t) (ht : t < b) :
    HasDerivAt (fun r =>
        W.E r (fun x => (l.path m b r).F x - (k.path n b r).F x))
      (W.E t (W.remainder l k m n b t)) t :=
  W.derivative ((l.site m b).diff (k.site n b)) hb ha ht

lemma drift_bound (ht : t ∈ Icc W.a W.b)
    (h₁ : ∀ x, |(l.path m b t).u x - (W.P t).u x| ≤ A)
    (h₂ : ∀ x, |(k.path n b t).u x - (W.P t).u x| ≤ B)
    (h₃ : ∀ x, |(l.path m b t).u x - (k.path n b t).u x| ≤ D) :
    |W.E t (W.remainder l k m n b t) + (m.val-n.val)/2 * W.Γ t| ≤
      (Leaf.delta W.m m + (A+B)/2)*D + Leaf.delta m n*B := by
  unfold Γ
  rw [← W.scale]
  have h₄ := W.drift_eg (t:=t) ((l.site m b).diff (k.site n b))
  have h₅ := (eg_const ((m.val-n.val)/2)).mul ((W.P t).egu.pow 2)
  unfold remainder
  rw [← W.add _ h₄ h₅]
  refine W.bound ht (h₄.add h₅) fun x => ?_
  convert shift_bound (m:=m) (n:=n) (h:=W.m) ((W.P t).bu x) ((k.path n b t).bu x)
    (h₁ x) (h₂ x) (h₃ x) using 2
  simp only [drift,Test.gen,Test.diff,Leaf.site]
  congr 1
  ring

end
end OddSpin.Heat.Window
