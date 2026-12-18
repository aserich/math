module
public import UE.Middle

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {A M V : Type} [Fintype A] [Fintype M] [Fintype V] {k n m l j : ℕ}
  {a b c t r p s ε δ : ℝ} {P Q : UE.Dist A} {f g : A → ℝ}
variable {W : Rules A M k}
variable [DecidableEq A] [Nonempty V] {z : V → A}
variable [DecidableEq V] [Nonempty A]
variable {S : Finset V} {x : Table V m k}
variable {d : Market k} {Y : Sample V M m k}

def insideBudget (d : Market k) (t : ℝ) (x : Table V m k) :=
  ¬(1-d.b)*t*Fintype.card V < d.bill x

theorem far_slice (W : Rules A M k) (d : Market k) (x : Table V m k) (s : Config M m)
    (ht : 0 ≤ t) :
    (orbit (d.record x)).E (fun g =>
      sliceCount W (fun z => t < skew z) (shuffle x g.val,s)) ≤
      exp (-(1-d.b)*(t^2/4)*Fintype.card V + d.bill x*log (Fintype.card A) +
        tariff A d (Fintype.card V) m) := by
  let P (e) := W.test (s e)
  let F (z : V → A) := t < skew z
  have he (y : Table V m k) : sliceCount W F (y,s) =
      restricted P F y * surplus A (Fintype.card V) m := by
    rw [restricted,Finset.sum_mul]; rfl
  change (orbit (d.record x)).E (fun g => sliceCount W F (shuffle x g.val,s)) ≤ _
  simp_rw [he,Dist.right]
  have hi := orbit_bound x d P (fun _ => 0)
    (fun e => Or.inl ⟨(W.ue _).single,le_rfl⟩) F ht (fun _ h => le_of_lt h)
  refine (mul_le_mul_of_nonneg_right hi (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  simp only [sum_const_zero]
  congr 1
  ring

theorem far_upper (W : Rules A M k) (d : Market k) (V : Type) [Fintype V] [DecidableEq V]
    [Nonempty V] (m : ℕ) (ht : 0 ≤ t) (ha : a * log (Fintype.card A) ≤ t^2/8) :
    (game W V m).E (fun X => mask (insideBudget d a X.1) *
      sliceCount W (fun z => t < skew z) X) ≤
      exp (-(1-d.b)*(t^2/8)*Fintype.card V + tariff A d (Fintype.card V) m) := by
  rw [game,Dist.prod_E,orbit_average d]
  refine le_trans (Dist.mono _ ?_) (le_of_eq (Dist.const _ _))
  intro x
  rw [Dist.swap]
  refine le_trans (Dist.mono _ ?_) (le_of_eq (Dist.const _ _))
  intro s
  have hu (g : Match (d.record x) (d.record x)) :
      insideBudget d a (shuffle x g.val) = insideBudget d a x := by
    have hh : Respects (d.record x) g.val := g.property
    rw [insideBudget,insideBudget,hh.paid]
  dsimp only
  simp_rw [hu,Dist.left]
  by_cases hh : insideBudget d a x
  · rw [keep hh,one_mul]
    refine (far_slice W d x s ht).trans (exp_le_exp.mpr ?_)
    have hl : d.bill x ≤ (1-d.b)*a*Fintype.card V := le_of_not_gt hh
    linarith only [mul_le_mul_of_nonneg_right hl (log_natCast_nonneg (Fintype.card A)),
      mul_le_mul_of_nonneg_right ha (mul_nonneg (sub_nonneg.mpr d.hb.2)
        (Nat.cast_nonneg (α := ℝ) (Fintype.card V)))]
  rw [drop hh,zero_mul]
  exact (exp_pos _).le

theorem far_estimate (W : Rules A M k) (d : Market k) (hb : d.b < 1)
    (ht : 0 < t) (ha : a * log (Fintype.card A) ≤ t^2/8) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      Fintype.card V = n → ∀ {m}, m ≤ n →
      (game W V m).E (fun X => mask (insideBudget d a X.1) *
        sliceCount W (fun z => t < skew z) X) ≤ ε := by
  let r := (1-d.b)*(t^2/8)/2
  have hr : 0 < r := by unfold r; have := sub_pos.mpr hb; positivity
  filter_upwards [exp_small hr he,tariff_small A d zero_le_one hr] with n hh hu
  intro V _ _ _ hn m hm
  refine (far_upper W d V m ht.le ha).trans ((exp_le_exp.mpr ?_).trans hh)
  have he' := hu (m := m) (by rw [one_mul]; exact_mod_cast hm)
  rw [hn]
  unfold r at *
  linarith only [he']

end
end UE

