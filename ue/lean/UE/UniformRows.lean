module
public import UE.Threshold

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

open scoped Classical

def style (d : Prop) : Sampling :=
  if d then .distinct else .replacement

def allowed (d : Prop) (V : Type) [Fintype V] (k : ℕ) :=
  univ.filter (fun u : Fin k → V => d → Function.Injective u)

omit [DecidableEq V] [Nonempty V] in
theorem rows_nonempty (d : Prop) (hk : k ≤ Fintype.card V) :
    (allowed d V k).Nonempty := by
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k) ≤ Fintype.card V by simpa)
  exact ⟨g,mem_filter.mpr ⟨mem_univ _,fun _ => g.injective⟩⟩

theorem uniform_rows (d : Prop) (hk : k ≤ Fintype.card V) (u : Row V k) :
    slots (style d) V k u =
      if u ∈ allowed d V k then ((allowed d V k).card:ℝ)⁻¹ else 0 := by
  by_cases hd : d
  · rw [style,ite_eq_left hd,slots,iid_uniform]
    let P := uniformLaw (Config V k)
    have h : P.E (fun x => mask (Function.Injective x)) =
        (allowed d V k).card / (Fintype.card (Config V k):ℝ) := by
      rw [show P = UE.Dist.uniform (Config V k) from rfl, Dist.uniform_E]
      simp only [mask_def,sum_boole,allowed,hd,true_implies]
    have hn : 0 < (allowed d V k).card := card_pos.mpr (rows_nonempty d hk)
    have e := favor_at (P := P) (f := fun x => mask (Function.Injective x))
      (fun _ => mask_nn _) u
    rw [h] at e
    apply mul_left_cancel₀ (show (allowed d V k).card / (Fintype.card (Config V k):ℝ) ≠ 0 by positivity)
    rw [e]
    have hm : u ∈ allowed d V k ↔ Function.Injective u := by simp [allowed,hd]
    by_cases ht : Function.Injective u
    · rw [ite_eq_left (hm.mpr ht),keep ht,mul_one]
      change (Fintype.card (Config V k):ℝ)⁻¹ = _
      field_simp
    rw [ite_eq_right (mt hm.mp ht),drop ht,mul_zero,mul_zero]
  · have hh : allowed d V k = univ := by ext; simp [allowed,hd]
    rw [style,ite_eq_right hd,slots,iid_uniform,hh,ite_eq_left (mem_univ _),card_univ]
    rfl

omit [DecidableEq A] [Fintype A] [Nonempty A] in
theorem finite_probability (W : Rules A M k) (d : Prop) (hk : k ≤ Fintype.card V)
    (F : Sample V M m k → Prop) :
    chance (law W (style d) V m) F =
      ∑ X ∈ univ.filter F, ∏ i,
        (if X.1 i ∈ allowed d V k then ((allowed d V k).card:ℝ)⁻¹ else 0) * W.law (X.2 i) := by
  rw [chance,Dist.E,sum_filter]
  apply sum_congr rfl
  intro X _
  rw [law,Dist.prod_apply,prod_mul_distrib]
  simp_rw [← uniform_rows d hk]
  simp only [mask,mul_ite,mul_one,mul_zero]
  rfl

end
end UE

