module
public import ModuleSAT.TwoScalar

@[expose] public section
namespace ModuleSAT.TwoForm
open Real Finset Filter Topology
noncomputable section

variable {F G : Type} [AddCommGroup F] [AddCommGroup G] [Fintype F] [Fintype G]
  {p : Dist (G →+ F)} {μ : Law G} {k : ℕ} {t u v ρ : ℝ}

/-- The true coin picks the second coordinate. -/
def pr (F : Type) [AddCommGroup F] (b : Bool) : F × F →+ F :=
  if b then AddMonoidHom.snd F F else AddMonoidHom.fst F F

def pair (F : Type) [AddCommGroup F] [Fintype F] (hr : ρ ∈ Set.Icc (0:ℝ) 1) :=
  (toss hr).image (pr F)

omit [Fintype F] in
theorem pr_onto (b : Bool) : Function.Surjective (pr F b) := by
  intro y
  exact ⟨(y,y),by cases b <;> rfl⟩

theorem pair_onto (hr : ρ ∈ Set.Icc (0:ℝ) 1) : AllOnto (pair F hr) := by
  intro f hf
  obtain ⟨b,_,rfl⟩ := image_pos.mp hf
  exact pr_onto _

theorem pair_E (hr : ρ ∈ Set.Icc (0:ℝ) 1) (f : (F × F →+ F) → ℝ) :
    (pair F hr).E f = ρ*f (pr F true) + (1-ρ)*f (pr F false) := by
  rw [pair,Dist.image_E]
  simp [Dist.E,toss]

theorem touched (hu : 0 ≤ u) : 1 - exp (-u) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hu)), sub_le_self _ (exp_pos _).le⟩

def axes (F : Type) [AddCommGroup F] [Fintype F] (hu : 0 ≤ u) (hv : 0 ≤ v) : Law (F × F) :=
  ((binary (pr F true).ker (touched hu)).prod
    (binary (pr F false).ker (touched hv))).image fun x => x.1 ⊓ x.2

theorem one_axis (hu : 0 ≤ u) (C S : AddSubgroup G) :
    (binary C (touched hu)).E (above S) = exp (-(u * hit S C)) := by
  rw [binary_E]
  by_cases h : S ≤ C <;> simp [hit,above,mask,h]

theorem axes_above (hu : 0 ≤ u) (hv : 0 ≤ v) (S : AddSubgroup (F × F)) :
    (axes F hu hv).E (above S) = exp (-(u*hit S (pr F true).ker + v*hit S (pr F false).ker)) := by
  rw [axes,Dist.image_E,Dist.prod_E,neg_add,exp_add,← one_axis hu,← one_axis hv]
  simp only [above,le_inf_iff,mask_and,Dist.left,Dist.right]
  rfl

theorem size_product (F : Type) [AddCommGroup F] [Fintype F] :
    log (Nat.card (F × F)) = 2 * log (Nat.card F) := by
  have hp := Nat.card_pos (α := F)
  rw [Nat.card_prod,Nat.cast_mul,log_mul (by positivity) (by positivity),two_mul]

theorem size_axis (b : Bool) : hsize (pr F b).ker = log (Nat.card F) := by
  have he := image_cost ⊤ (pr F b)
  rw [AddSubgroup.map_top_of_surjective _ (pr_onto b),cost,top_inf_eq,hsize_top,hsize_top,
    size_product] at he
  linarith

omit [Fintype F] in
theorem axes_meet : (pr F true).ker ⊓ (pr F false).ker = ⊥ := by
  ext x
  rw [AddSubgroup.mem_inf,AddMonoidHom.mem_ker,AddMonoidHom.mem_ker,AddSubgroup.mem_bot]
  exact ⟨fun h => Prod.ext h.2 h.1,by rintro rfl;exact ⟨rfl,rfl⟩⟩

theorem axes_size (F : Type) [AddCommGroup F] [Fintype F] (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (axes F hu hv).E hsize = (exp (-u) + exp (-v)) * log (Nat.card F) := by
  simp only [axes,Dist.image_E,Dist.prod_E,binary_E,axes_meet,hsize_bot,inf_top_eq,
    top_inf_eq,size_axis,hsize_top,size_product]
  ring

theorem scalar.mean (h : scalar F) (hr : ρ ∈ Set.Icc (0:ℝ) 1) (ht : 0 ≤ t)
    (μ : Law (F × F)) (k : ℕ) :
    let s := t*xorRate k (z (pair F hr) μ)
    (update (iid (pair F hr) k) t 0 μ).E hsize =
      (exp (-(ρ*s)) + exp (-((1-ρ)*s))) * log (Nat.card F) := by
  intro s
  have hs : 0 ≤ s := mul_nonneg ht (mul_nonneg (Nat.cast_nonneg _)
    (pow_nonneg (z_mem _ _).1 _))
  rw [← axes_size F (mul_nonneg hr.1 hs) (mul_nonneg (sub_nonneg.mpr hr.2) hs)]
  apply congrArg (fun ν : Law (F × F) => ν.E hsize)
  apply upper_ext
  intro S
  rw [axes_above,update,site_above (rates_nn _ ht le_rfl _),rates,zero_add,charge_scale,
    h.arrivals _ _ _ _ (by simp [hit,mask]),pair_E]
  unfold s
  ring_nf

end
end ModuleSAT.TwoForm
