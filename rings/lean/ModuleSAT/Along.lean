module
public import ModuleSAT.Chord

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {f g : Rate G} {r : ℝ}

def along (x f : Rate G) (s : ℝ) := (site (s • x)).E f

theorem along_ct (x f : Rate G) : Continuous (along x f) :=
  (Dist.E_ct f).comp (site_ct.comp (continuous_id.smul continuous_const))

theorem along_start (x f : Rate G) : along x f 0 = f ⊤ := by
  rw [along,zero_smul,site_zero,point_E]

theorem along_mono (hx : 0 ≤ x) (hf : Antitone f) :
    MonotoneOn (along x f) (Set.Ici 0) := by
  intro s hs t ht he
  exact ((Freer.of_le (smul_le_smul_of_nonneg_right he hx)).site_le
    (smul_nonneg ht hx) (smul_nonneg hs hx)).anti hf

theorem along_deriv (hx : 0 ≤ x) (f : Rate G) (hs : 0 < s) :
    HasDerivAt (along x f) (-charge x (effect (site (s • x)) f)) s := by
  let g (t : ℝ) := ∑ S, coeff f S * exp (-(t * charge x (hit S)))
  have he : along x f =ᶠ[𝓝 s] g := by
    filter_upwards [lt_mem_nhds hs] with t ht
    simp only [along,g,site_E (smul_nonneg ht.le hx),charge_scale]
  refine HasDerivAt.congr_of_eventuallyEq ?_ he
  rw [effect_expansion,charge,← sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro U _
  rw [site_above (smul_nonneg hs.le hx),charge_scale]
  exact ((hasDerivAt_id' s).mul_const (charge x (hit U))).fun_neg.exp.const_mul
    (coeff f U) |>.congr_deriv (by ring)

def arrive (x : Rate G) (r : ℝ) (f : Rate G) : Rate G := fun U =>
  r * f U - charge x (fun C => f U - f (U ⊓ C))

theorem arrive_mono (hx : 0 ≤ x) (hr : charge x (hit ⊤) ≤ r)
    (hf : Antitone f) : Antitone (arrive x r f) := by
  intro S T he
  have hh (C : AddSubgroup G) :
      f S - f (S ⊓ C) - (f T - f (T ⊓ C)) ≤ hit ⊤ C * (f S - f T) := by
    by_cases h : ⊤ ≤ C
    · simp [top_le_iff.mp h,hit,mask]
    rw [hit,keep h,one_mul]
    linarith [hf (inf_le_inf he (le_refl C))]
  have hh' := charge_mono hx (f := (fun C => f S - f (S ⊓ C)) -
    (fun C => f T - f (T ⊓ C))) (g := fun C => hit ⊤ C * (f S - f T)) hh
  have h := mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr (hf he))
  rw [charge_sub,show charge x (fun C => hit ⊤ C * (f S - f T)) =
    charge x (hit ⊤) * (f S - f T) by simp [charge,Finset.sum_mul,mul_assoc]] at hh'
  unfold arrive
  linarith

theorem along_response (hx : 0 ≤ x) (r : ℝ) (f : Rate G) (s : ℝ) (hs : 0 < s) :
    HasDerivAt (along x f) (along x (arrive x r f) s - r * along x f s) s := by
  refine (along_deriv hx f hs).congr_deriv ?_
  unfold along effect
  rw [charge_E _ _ (fun U C => f U - f (U ⊓ C))]
  unfold arrive
  rw [Dist.sub,Dist.left]
  ring

end
end ModuleSAT

