module

public import Capacity.Channel

/-! Two one-sided continuity bounds. Replacing the input law costs a
fraction of the gain. Replacing the channel costs at most one extra bit.
All inequalities allow zero transition probabilities. -/
@[expose] public section
namespace Capacity
noncomputable section

namespace FD

def coin (a : ℝ) (ha : a ∈ Set.Ico (0:ℝ) 1) : FD Bool where
  mass b := if b then a else 1-a
  nn := by intro b;split;exact ha.1;exact sub_nonneg.mpr ha.2.le
  total := by simp

theorem coin_E {a : ℝ} (ha : a ∈ Set.Ico (0:ℝ) 1) (f : Bool → ℝ) :
    (coin a ha).E f = a*f true + (1-a)*f false := by simp [E,coin]

theorem coin_ent {a : ℝ} (ha : a ∈ Set.Ico (0:ℝ) 1) : (coin a ha).ent ≤ 1 := by
  refine (ent_le _).trans_eq ?_
  simpa only [ent_unif,B₂,Fintype.card_bool,Fintype.card_fin] using ent_fair

variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]

theorem split_dominated (p q : FD A) {a : ℝ} (ha : a ∈ Set.Ico (0:ℝ) 1)
    (h : ∀ i,a*p i ≤ q i) :
    ∃ r : FD A,(coin a ha).bind (fun b ↦ if b then p else r) = q := by
  have ht := sub_pos.mpr ha.2
  let r : FD A := {
    mass i := (q i-a*p i)/(1-a)
    nn i := div_nonneg (sub_nonneg.mpr (h i)) ht.le
    total := by
      rw [← Finset.sum_div,Finset.sum_sub_distrib,← Finset.mul_sum,p.total,q.total,mul_one,
        div_self ht.ne'] }
  refine ⟨r,?_⟩
  ext i
  rw [bind_apply,coin_E]
  change a*p i + (1-a)*((q i-a*p i)/(1-a)) = _
  rw [mul_div_cancel₀ _ ht.ne',add_sub_cancel]

/-- Randomly switch channels without announcing the switch. -/
theorem hidden_selector (p : FD A) (r : FD I) (k : I → A → FD B) :
    r.E (fun i ↦ p.pay (k i)) - r.ent ≤ p.pay (fun a ↦ r.bind (fun i ↦ k i a)) := by
  have he : p.bind (fun a ↦ r.bind (fun i ↦ k i a)) =
      r.bind (fun i ↦ p.bind (k i)) := by
    apply ext_E
    intro f
    simp only [bind_E]
    exact swap _ _ _
  have h1 := r.ent_bind_ge (fun i ↦ p.bind (k i))
  have h2 : p.E (fun a ↦ (r.bind fun i ↦ k i a).ent) ≤
      r.ent + r.E (fun i ↦ p.E (fun a ↦ (k i a).ent)) := by
    rw [r.swap p (fun i a ↦ (k i a).ent),← p.const r.ent,← FD.add]
    apply mono
    intro a
    exact sub_le_iff_le_add.mp (r.pay_le fun i ↦ k i a)
  unfold pay
  rw [he,FD.sub]
  linarith only [h1,h2]

theorem pay_dominated (p : FD A) (k l : A → FD B)
    {a : ℝ} (ha : a ∈ Set.Ico (0:ℝ) 1) (h : ∀ x y, a*k x y ≤ l x y) :
    a*p.pay k - 1 ≤ p.pay l := by
  choose r hr using fun x ↦ split_dominated (k x) (l x) ha (h x)
  let m := fun (b : Bool) (x : A) ↦ if b then k x else r x
  have hu := p.hidden_selector (coin a ha) m
  rw [coin_E,show (fun x ↦ (coin a ha).bind (fun i ↦ m i x)) = l from funext hr] at hu
  change a*p.pay k + (1-a)*p.pay r - (coin a ha).ent ≤ _ at hu
  linarith only [hu,coin_ent ha,mul_nonneg (sub_nonneg.mpr ha.2.le) (p.pay_nonneg r)]

end FD

namespace Ch
variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]

def table (k : A → FD B) : Ch A := ⟨B,k⟩

theorem gain_dominated (p : FD A) (x : Ch A) (k l : A → FD B)
    {a : ℝ} (ha : a ∈ Set.Ico (0:ℝ) 1) (h : ∀ u v, a*k u v ≤ l u v) :
    a*(table k).gain p x - 1 ≤ (table l).gain p x := by
  rw [gain_post,gain_post,← FD.mul_left,← (p.bind x.law).const 1,← FD.sub]
  exact FD.mono _ fun _ ↦ FD.pay_dominated _ k l ha h

theorem gain_concave (x y : Ch A) (r : FD I) (q : I → FD A) :
    r.E (fun i ↦ y.gain (q i) x) ≤ y.gain (r.bind q) x := by
  have he : (fun a ↦ ((x.pair y).law a).bind (fun z ↦ FD.pure z.1)) = x.law := by
    funext a
    apply FD.ext_E
    intro f
    change (((x.law a).tensor (y.law a)).bind (fun z : x.Y × y.Y ↦ FD.pure z.1)).E f = _
    simp only [FD.bind_E,FD.tensor_E,FD.pure_E,FD.const]
  have h := FD.loss_concave (x.pair y).law (fun z ↦ FD.pure z.1) r q
  rw [he] at h
  exact h

theorem gain_input (x y : Ch A) (p q : FD A) {a : ℝ} (ha : a ∈ Set.Ico (0:ℝ) 1)
    (h : ∀ u, a*p u ≤ q u) :
    a*y.gain p x ≤ y.gain q x := by
  obtain ⟨r,hr⟩ := p.split_dominated q ha h
  have hu := gain_concave x y (FD.coin a ha) (fun b ↦ if b then p else r)
  rw [hr,FD.coin_E] at hu
  exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ha.2.le)
    (gain_nonneg r y x))).trans hu

end Ch
end
end Capacity

