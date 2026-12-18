import Fibres
open Real Finset Filter Topology
open scoped symmDiff
noncomputable section
namespace Codes.Pools
variable {n : ℕ}

def fixed (p r : ℝ) := p = r^2 ∧ r = p^2

/-- Site contributions in bits, three XOR checks, two variables per batch. -/
def siteGain (p : ℝ) := 3*(1-p)-(1-p^3)
def shifted (p r : ℝ) :=
  (siteGain p + siteGain r - 3*(1-p)*(1-r) + 2 - 3)/2

theorem formula (p r : ℝ) : shifted p r = (p^3 + r^3 - 3*p*r)/2 := by
  unfold shifted siteGain
  ring

theorem fixed_iff (p r : ℝ) : fixed p r ↔ (p=0 ∧ r=0) ∨ (p=1 ∧ r=1) := by
  constructor
  · rintro ⟨hp,hr⟩
    have e : p * (p-1) * (p^2+p+1) = 0 := by
      rw [hr] at hp
      linear_combination -hp
    have hl : 0 < p^2+p+1 := by nlinarith [sq_nonneg (p+1/2)]
    rcases mul_eq_zero.mp (Or.resolve_right (mul_eq_zero.mp e) hl.ne') with h|h
    · simp [hr,h]
    · simp [hr,sub_eq_zero.mp h]
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num [fixed]

theorem ceiling {a b left right dep : ℝ} (hl : left ≤ b) (hr : right ≤ a)
    (hd : a+b-1 ≤ dep) (hn : 0 ≤ dep) :
    (left + right - 3*dep)/2 ≤ 1/2 := by linarith

theorem erasures {p r : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    shifted p r ≤ 1/2 := by
  rw [formula,mul_assoc (3:ℝ) p r]
  exact ceiling (a:=r) (b:=p) (left:=p^3) (right:=r^3) (dep:=p*r)
    (pow_le_of_le_one hp.1 hp.2 (by decide)) (pow_le_of_le_one hr.1 hr.2 (by decide))
    (by nlinarith [mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hr.2)]) (mul_nonneg hp.1 hr.1)

theorem half_bit :
    Tendsto entropyRate atTop (𝓝 0) ∧
    IsGreatest {z | ∃ p r : ℝ, fixed p r ∧ shifted p r = z} 0 ∧
    IsGreatest {z | ∃ p r : ℝ, p ∈ Set.Icc (0:ℝ) 1 ∧ r ∈ Set.Icc (0:ℝ) 1 ∧ shifted p r = z}
      (1/2) ∧ ¬fixed 0 1 := by
  refine ⟨true_entropy,⟨⟨0,0,by norm_num [fixed,formula]⟩,?_⟩,
    ⟨⟨0,1,by norm_num [formula]⟩,?_⟩,by norm_num [fixed]⟩
  · rintro _ ⟨p,r,h,rfl⟩
    rcases (fixed_iff p r).mp h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num [formula]
  · rintro _ ⟨p,r,hp,hr,rfl⟩
    exact erasures hp hr

open scoped Classical
theorem fair (e : Wiring n) (z : Labels n) (bit : Labels n → Prop)
    (hf : ∀ x : Labels n, bit (x.1ᶜ,x.2ᶜ) ↔ ¬bit x) :
    ((fibre e z).filter bit).card = ((fibre e z).filter fun x => ¬bit x).card := by
  let f : Labels n → Labels n := fun x => (x.1ᶜ,x.2ᶜ)
  have he (x : Labels n) : parity e (f x) = parity e x := by
    funext j
    simp [f,parity]
    tauto
  have hi : Function.Involutive f := fun x => by simp [f]
  apply Finset.card_bij' (fun x _ => f x) (fun x _ => f x)
  · intro x hx
    simp [fibre,he,show bit (f x) ↔ ¬bit x from hf x] at hx ⊢
    exact hx
  · intro x hx
    simp [fibre,he,show bit (f x) ↔ ¬bit x from hf x] at hx ⊢
    exact hx
  · exact fun x _ => hi x
  · exact fun x _ => hi x
end Codes.Pools
