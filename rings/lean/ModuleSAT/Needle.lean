module
public import ModuleSAT.Rectangle

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {L M : Kernel G n} {P Q : Ensemble G n} {R : Row G F k n} {v : Fin k → Fin n} {p : Fin n} {u : List (AddSubgroup G)}

def needle (C : AddSubgroup G) (s : ℝ) : Rate G := s • (point C).val

theorem needle_nn (C : AddSubgroup G) (h : 0 ≤ s) : 0 ≤ needle C s :=
  fun U => mul_nonneg h ((point C).nn U)

theorem charge_needle (C : AddSubgroup G) (s : ℝ) (f : Rate G) :
    charge (needle C s) f = s * f C := by
  rw [needle,charge_scale]
  exact congrArg (s*·) (point_E C f)

theorem site_add (hx : 0 ≤ x) (hy : 0 ≤ y) :
    site (x+y) = site x ⊠ₘ site y := by
  apply upper_ext
  intro S
  rw [site_above (add_nonneg hx hy),join_above,site_above hx,site_above hy,
    charge_left,neg_add,Real.exp_add]

def flipLaw (s : ℝ) : Dist Bool :=
  ⟨touch s,touch_nn s,by simp [touch]⟩

theorem flipLaw_E (hs : 0 ≤ s) (f : Bool → ℝ) :
    (flipLaw s).E f = (1 - exp (-s)) * f true + exp (-s) * f false := by
  simp [Dist.E,flipLaw,touch,max_eq_left hs]

theorem site_needle (C : AddSubgroup G) (hs : 0 ≤ s) :
    site (needle C s) = (flipLaw s).image (fun b => if b then C else ⊤) := by
  apply upper_ext
  intro S
  rw [site_above (needle_nn C hs),charge_needle,Dist.image_E,flipLaw_E hs]
  by_cases h : S ≤ C <;> simp [hit,above,mask,h]

theorem site_needle_E (C : AddSubgroup G) (hs : 0 ≤ s) (f : Rate G) :
    (site (needle C s)).E f = f C + exp (-s)*(f ⊤ - f C) := by
  rw [site_needle C hs,Dist.image_E,flipLaw_E hs]
  simp
  ring

theorem exp_survival (ha : 0 < a) :
    exp (-(1/a)) ≤ 1 - 1/(a+1) := by
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have he : 0 ≤ 1 - 1/(a+1) := sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by linarith))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1/a)) he)
  field_simp
  linarith

variable [NeZero n]

theorem uni_E (f : Fin n → ℝ) : (uni n).E f = (∑ i, f i)/n := by
  rw [uni,Dist.uniform_E,Fintype.card_fin]

theorem uni_test (p : Fin n) (a b : ℝ) :
    ((uni n).E fun q => if p = q then a else b) = a + (1 - 1/(n:ℝ)) * (b-a) := by
  have he : ((uni n).E fun q => mask (q=p)) = 1/(n:ℝ) := by
    rw [Dist.test]
    change (Fintype.card (Fin n):ℝ)⁻¹ = _
    simp
  have hh (q : Fin n) : (if p = q then a else b) = b + mask (q=p) * (a-b) := by
    by_cases h : p = q <;> simp [mask,h,Ne.symm]
  simp only [hh,Dist.add,Dist.const,Dist.right,he]
  ring

def ticket (p : Fin n) (C : AddSubgroup G) : Law G :=
  (uni n).image (fun q => if p = q then C else ⊤)

theorem ticket_order (ha : 0 < a) (hn : (n:ℝ) = a+1)
    (p : Fin n) (C : AddSubgroup G) :
    Below (site (needle C (1/a))) (ticket p C) := by
  intro f hf
  rw [site_needle_E C (by positivity),ticket,Dist.image_E]
  simp only [apply_ite f]
  rw [uni_test,hn]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (exp_survival ha)
    (sub_nonneg.mpr (hf le_top)))

end
end ModuleSAT

