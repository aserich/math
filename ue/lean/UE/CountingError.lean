module
public import UE.RecordedPrices
public import UE.ExactProfile
public import UE.LevelSet

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {k n m l j : ℕ} {a c b p s y z ε δ : ℝ}


namespace Market
open scoped Classical
variable (d : Market k)

def recordCap := (2*(⌈1/d.γ⌉₊+2))^d.T

theorem palette_card (i : ℕ) :
    (d.palette i).card ≤ (2*(⌈1/d.γ⌉₊+2))^i := by
  let L := 2*(⌈1/d.γ⌉₊+2)
  have he : d.limitVote + 2 ≤ L := by
    have hh : d.limitVote ≤ ⌈1/d.γ⌉₊+1 := by
      apply Nat.ceil_le.mpr
      rw [Nat.cast_add,Nat.cast_one]
      exact add_le_add (Nat.le_ceil _) d.hb.2
    unfold L
    omega
  induction i with
  | zero => simp [palette]
  | succ i ih =>
    have hp : 0 < L^i := pow_pos (by omega) _
    rw [palette,pow_succ]
    refine le_trans (card_union_le _ _) ?_
    have hh (f : ℝ × ℕ → ℝ) :
        (insert 1 (((d.palette i) ×ˢ range d.limitVote).image f)).card ≤
        (d.palette i).card * d.limitVote + 1 := by
      refine (card_insert_le ..).trans ?_
      refine Nat.add_le_add_right ((card_image_le).trans ?_) _
      rw [card_product,card_range]
    refine le_trans (Nat.add_le_add ih (hh _)) ?_
    refine le_trans (Nat.add_le_add_left (Nat.add_le_add_right
      (Nat.mul_le_mul_right d.limitVote ih) 1) _) ?_
    refine le_trans ?_ (Nat.mul_le_mul_left (L^i) he)
    rw [Nat.mul_add (L^i) d.limitVote 2]
    change L^i + (L^i * d.limitVote + 1) ≤ _
    omega

theorem color_cap : Fintype.card d.Color ≤ (d.recordCap*2)^d.recordCap := by
  have ht : d.T ≤ d.recordCap := by
    unfold recordCap
    exact (Nat.lt_two_pow_self (n:=d.T)).le.trans (Nat.pow_le_pow_left (by omega) _)
  unfold Color
  rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,Fintype.card_fin]
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right 2 (d.palette_card _)) _).trans
    (Nat.pow_le_pow_right (by change 0 < d.recordCap * 2; have := d.hT;omega) ht)

end Market

def logConstant (Q k C : ℕ) (c : ℝ) :=
  let h := (((C*2)^C:ℕ):ℝ)
  let q := (Q:ℝ)
  (q + h*q*(2+2*log (c*k+1))) / log 2 + (q + 2*h*q)

theorem tariff_log (A : Type) [Fintype A] (d : Market k)
    (hc : 0 ≤ c) (hn : 0 < n) (hm : (m:ℝ) ≤ c*n) :
    tariff A d n m ≤ logConstant (Fintype.card A) k d.recordCap c * log ((n:ℝ)+1) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hd : log 2 ≤ log ((n:ℝ)+1) := log_le_log (by norm_num) (by linarith)
  have hl : log (((m*k:ℕ):ℝ)+1) ≤ log (c*k+1) + log ((n:ℝ)+1) := by
    rw [← log_mul (by positivity) (by positivity)]
    apply log_le_log (by positivity)
    rw [Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α:=ℝ) k),
      Nat.cast_nonneg (α:=ℝ) n,mul_nonneg hc (Nat.cast_nonneg (α:=ℝ) k)]
  let q := (Fintype.card A:ℝ)
  let h := (((d.recordCap*2)^d.recordCap:ℕ):ℝ)
  let B := q+h*q*(2+2*log (c*k+1))
  have hq : 0 ≤ q := by unfold q; positivity
  have hp : 0 ≤ h := by unfold h; positivity
  have hlog : 0 ≤ log (c*k+1) := log_nonneg (by simpa using
    (mul_nonneg hc (Nat.cast_nonneg (α:=ℝ) k)))
  have hb : 0 ≤ B := by unfold B; positivity
  have h2 : (0:ℝ) < log 2 := log_pos (by norm_num)
  have hm' : 0 ≤ log (((m*k:ℕ):ℝ)+1) := log_nonneg (by simp; positivity)
  have hB := mul_le_mul_of_nonneg_left hd (div_nonneg hb h2.le)
  rw [div_mul_cancel₀ _ h2.ne'] at hB
  have hh : (Fintype.card d.Color:ℝ) ≤ h := Nat.cast_le.mpr d.color_cap
  have hu := mul_le_mul_of_nonneg_right hh
    (mul_nonneg hq (by positivity : 0 ≤ 2+2*log (((m*k:ℕ):ℝ)+1)))
  have hv := mul_le_mul_of_nonneg_left hl (mul_nonneg hp hq)
  change q+_+_ ≤ (B/log 2 + (q+2*h*q)) * _
  unfold B q at *
  linarith only [hB,hu,hv]


variable {V A : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype A] [DecidableEq A] [Nonempty A] {d : Market k}

def recordError (A : Type) [Fintype A] (d : Market k) (c : ℝ) (n : ℕ) :=
  logConstant (Fintype.card A) k d.recordCap c * log ((n:ℝ)+1)

/-- Full type penalty with a uniform logarithmic cost, even for an impossible type. -/
theorem type_bound (x : Table V m k) (d : Market k) (P : Fin m → Row A k → Prop)
    (I : Finset (Fin m)) (hp : ∀ e ∉ I, Single (P e)) (θ : UE.Dist A)
    (hc : 0 ≤ c) (hm : (m:ℝ) ≤ c*Fintype.card V) :
    (orbit (d.record x)).E (fun g =>
      restricted P (fun z => empirical z = θ) (shuffle x g.val)) ≤
    exp (((Fintype.card V:ℝ)-m+I.card+d.bill x) * log (Fintype.card A) -
      (1-d.b)*Fintype.card V * relativeToUniform θ + recordError A d c (Fintype.card V)) :=
  (type_cost x d P I hp θ).trans (exp_le_exp.mpr
    (add_le_add le_rfl (tariff_log A d hc Fintype.card_pos hm)))

omit [DecidableEq A] in
theorem internal_bound (P : Fin m → Row A k → Prop) (hp : ∀ i, Single (P i))
    (x : Table V m k) (ht : j < d.T) (r : ℝ)
    (hd : d.bill x ≤ balance x d.b (level (d.bid x j) r) + d.regret x)
    (hc : 0 ≤ c) (hm : (m:ℝ) ≤ c*Fintype.card V) :
    let S := level (d.bid x j) r
    let H := ((S.card:ℝ) - ∑ e, inside (x e) S + d.bill x)*log (Fintype.card A)
    (orbit (d.record x)).E (fun g => internalSolutions P (shuffle x g.val) S) ≤
      exp (H + recordError A d c (Fintype.card V)) ∧
    H ≤ ((1-d.b)*S.card + d.regret x)*log (Fintype.card A) := by
  intro S H
  refine ⟨(level_count P hp x ht r).trans (exp_le_exp.mpr
    (add_le_add le_rfl (tariff_log A d hc Fintype.card_pos hm))),
    mul_le_mul_of_nonneg_right ?_ (log_natCast_nonneg _)⟩
  rw [balance_apply] at hd
  unfold S
  linarith

