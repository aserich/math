module
public import UE.Skip
public import UE.JoinRepair
public import UE.ClashCost
public import UE.SupportCurve

@[expose] public section
namespace UE.Repair
open Real Finset Filter Topology Function
open scoped Classical
noncomputable section
variable {V X : Type} {m k K D n : ℕ}

variable {a b c u y : ℝ}

theorem poisson (ha : 0 ≤ a) (hb : 0 ≤ b) (hb' : b ≤ 1) (h : b ≤ a) (m : ℕ) :
    exp (-(m*a)) ≤ (1-b)^m + m*a^2 := by
  have hh : exp (-a) ≤ (1-b)+a^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 1+a by positivity)
    have h1 := mul_le_mul_of_nonneg_right (add_one_le_exp a) (exp_pos (-a)).le
    rw [← exp_add,add_neg_cancel,exp_zero] at h1
    nlinarith only [h1,h,mul_le_mul_of_nonneg_left h ha,pow_nonneg ha 3]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul,neg_add,exp_add,pow_succ]
    have h0 := exp_le_one_iff.mpr (neg_nonpos.mpr (show 0 ≤ (m:ℝ)*a by positivity))
    nlinarith only [mul_le_mul_of_nonneg_left hh (exp_pos (-(m*a))).le,
      mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hb'),mul_le_mul_of_nonneg_right h0 (sq_nonneg a),
      mul_nonneg (show 0 ≤ (m:ℝ)*a^2 by positivity) hb]

theorem compare (ha : 0 ≤ a) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hc : 0 ≤ c) (h : b ≤ k*a*u^(k-1)) :
    1-(1-b)^m ≤ 1-exp (-(k:ℝ)*c*u^(k-1)) + k*|m*a-c| + m*(k*a)^2 := by
  have ht := pow_le_one₀ hu.1 hu.2 (n := k-1)
  have hn := pow_nonneg hu.1 (k-1)
  have hh := poisson (mul_nonneg (by positivity) hn) hb hb' h m
  have hsq := pow_le_pow_left₀ (mul_nonneg (by positivity : 0 ≤ k*a) hn)
    (mul_le_of_le_one_right (by positivity) ht) 2
  let v := -(k:ℝ)*c*u^(k-1)
  let t := -(m*(k*a*u^(k-1)))
  have ht' : v ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by simp) hc) hn
  have h1 := mul_le_mul_of_nonneg_left (add_one_le_exp (t-v)) (exp_pos v).le
  rw [← exp_add,add_sub_cancel] at h1
  have h2 : v-t ≤ k*|m*a-c| := calc
    _ = k*(m*a-c)*u^(k-1) := by unfold v t; ring
    _ ≤ k*|m*a-c| * u^(k-1) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)) hn
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ht
  change exp t ≤ _ at hh
  change _ ≤ 1-exp v + _ + _
  nlinarith only [h1,hh,mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_left h2 (exp_pos v).le,
    mul_le_of_le_one_right (show 0 ≤ k*|m*a-c| by positivity) (exp_le_one_iff.mpr ht')]

def slope (k : ℕ) (y : ℝ) := ((k:ℝ)-1)*y*exp (-y)/survival y

def toll (k K D : ℕ) (c a r : ℝ) : ℝ :=
  k*|r-c| + r*k^2*a + r*k/D + r*k^2*a + r*k^4*K*a + r^2*k^4*K*a

variable [Fintype V] {P Q : UE.Dist V}

def blocked (P : UE.Dist V) (x : Table V m k) (K : ℕ) := chance P fun v => ¬ Free x K v

theorem failure {i : V} (hk : 3 ≤ k) (hy : UpperBranch k y) (ha : 0 ≤ a)
    (hp : ∀ v, P v ≤ a) (hq : skips P Q i) (hd : 0 < D)
    (x : Table V m k) (hx : ∀ e j, x e j ≠ i) :
    chance (iid (iid P k) m) (fun z => ¬Free (overlay i x z) (D*K+1) i) ≤
      survival y + slope k y * (blocked Q x K - survival y) +
        toll k K D (density k y) a (m*a) := by
  let R := iid (iid P k) m
  let b := bad i x K
  let B := fun z : Table V m k => ¬∀ e, ¬ b (z e)
  let A := fun z : Table V m k => ¬ (hits i z).card ≤ D ∨ repeatAt i z ∨ clash i (support x K) z
  have hh (z) (h : ¬ Free (overlay i x z) (D*K+1) i) : B z ∨ A z := by
    by_contra! h'
    unfold A at h'
    push Not at h'
    exact h (join hx h'.2.1 h'.2.2.1 h'.1 h'.2.2.2)
  refine (chance_mono R hh).trans ((chance_pair R B A).trans ?_)
  have ha' : chance R A ≤ _ := accidents ha hp (supp_small x K) hd
  have hb : chance R B = 1-(1-chance (iid P k) b)^m := by
    unfold B
    rw [chance_not, ← chance_not (iid P k) b]
    simp only [chance,mask_all,R]
    rw [iid_mult (iid P k) (fun r => mask (¬ b r))]
  rw [hb]
  have hu : blocked Q x K ∈ Set.Icc (0:ℝ) 1 := ⟨chance_nn ..,chance_le ..⟩
  have ht := compare (k := k) (m := m) ha (chance_nn _ b) (chance_le _ b) hu
    (density_pos (by omega : 0 < k) hy.pos).le
    ((miss_row hq x K).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hp i) (by positivity)) (pow_nonneg hu.1 _)))
  have hs := support_curve hk hy hu.1
  unfold slope toll
  rw [show (m:ℝ)*k*a = (m:ℝ)*a*k by ring] at ha'
  linarith only [hs,ha',ht]

def missing (P : UE.Dist V) (m k K : ℕ) :=
  (iid (iid P k) m).E fun x => blocked P x K

theorem step (hk : 3 ≤ k) (hy : UpperBranch k y) (ha : 0 ≤ a) (ha' : a < 1)
    (hp : ∀ v, P v ≤ a) (hd : 0 < D) {r : ℝ}
    (ih : ∀ Q : UE.Dist V, (∀ v, Q v ≤ a/(1-a)) → missing Q m k K ≤ survival y + r) :
    missing P m k (D*K+1) ≤ survival y + slope k y*r + toll k K D (density k y) a (m*a) := by
  unfold missing blocked chance
  rw [Dist.swap]
  apply (P.bounds (a := 0) _).2
  intro i
  refine ⟨chance_nn _ (fun x => ¬ Free x (D*K+1) i),?_⟩
  obtain ⟨Q,hq,hb⟩ := remove hp ha' i
  rw [← overlay_E hq]
  refine (on_pos _ (fun x hx => failure (K := K) hk hy ha hp hq hd x
    (avoids hq ((hp i).trans_lt ha') x hx))).trans ?_
  rw [Dist.add,Dist.add,Dist.const,Dist.const,Dist.left,Dist.sub,Dist.const]
  exact add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr (ih Q hb)) (support_slope hk hy).1) _) _

end
end UE.Repair
