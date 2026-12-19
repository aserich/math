module
public import ModuleSAT.Poisson

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}

def path (x y : Rate G) (s : ℝ) := x + s • (y - x)

omit [Finite G] in
theorem path_nn (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    0 ≤ path x y s := by
  intro C
  change 0 ≤ x C + s * (y C - x C)
  have he : 0 ≤ x C := hx C
  have he' : 0 ≤ y C := hy C
  nlinarith [mul_nonneg (sub_nonneg.mpr hs.2.le) he,mul_nonneg hs.1.le he']

theorem path_charge (x y f : Rate G) (s : ℝ) :
    charge (path x y s) f = charge x f + s * (charge y f - charge x f) := by
  rw [path,charge_left,charge_scale,charge_diff]

theorem site_mean (hx : 0 ≤ x) (hy : 0 ≤ y) (f : Rate G) :
    ∃ s ∈ Set.Ioo (0:ℝ) 1, (site y).E f - (site x).E f =
      -charge (y-x) (effect (site (path x y s)) f) := by
  let g (t : ℝ) := ∑ S, coeff f S * exp (-charge (path x y t) (hit S))
  let h (t : ℝ) := -charge (y-x) (effect (site (path x y t)) f)
  have hg : Continuous g := by
    unfold g
    simp only [path_charge]
    fun_prop
  have hh (t) (ht : t ∈ Set.Ioo (0:ℝ) 1) : HasDerivAt g (h t) t := by
    unfold g h
    rw [effect_expansion,charge,← Finset.sum_neg_distrib]
    apply HasDerivAt.fun_sum
    intro S _
    simp only [site_above (path_nn hx hy ht),path_charge,charge_diff]
    have he := ((hasDerivAt_id' t).mul_const (charge y (hit S) - charge x (hit S))).const_add
        (charge x (hit S))
    exact (he.fun_neg.exp.const_mul _).congr_deriv (by ring)
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope g h zero_lt_one hg.continuousOn hh
  refine ⟨s,hs,?_⟩
  have gy : g 1 = (site y).E f := by simp [g,path,site_E hy]
  have gx : g 0 = (site x).E f := by simp [g,path,site_E hx]
  rw [gy,gx,sub_zero,div_one] at he
  exact he.symm

/-- Order on rates. Fewer restrictions or larger subgroups make a site freer. -/
def Freer (x y : Rate G) :=
  ∀ f : Rate G, Antitone f → f ⊤ = 0 → charge y f ≤ charge x f

theorem Freer.of_le (h : y ≤ x) : Freer x y := by
  intro f hf ht
  exact sum_le_sum fun C _ => mul_le_mul_of_nonneg_right (h C) (ht.ge.trans (hf le_top))

theorem Freer.site_le (h : Freer x y) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Below (site x) (site y) := by
  intro f hf
  obtain ⟨s,_,he⟩ := site_mean hx hy f
  rw [← sub_nonneg,he,neg_nonneg,charge_diff,sub_nonpos]
  apply h
  · intro U W huw
    exact Dist.mono _ fun _ => sub_le_sub le_rfl (hf (inf_le_inf le_rfl huw))
  simp [effect]

theorem Freer.path_le (h : Freer x y) (hs : 0 ≤ s) : Freer x (path x y s) := by
  intro f hf ht
  rw [path_charge]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr (h f hf ht)))

theorem Freer.le_path (h : Freer y x) (hs : 0 ≤ s) : Freer (path x y s) x := by
  intro f hf ht
  rw [path_charge]
  exact le_add_of_nonneg_right (mul_nonneg hs (sub_nonneg.mpr (h f hf ht)))

theorem Freer.bill (h : Freer x y) (h' : Below μ ν) :
    charge (y-x) (ModuleSAT.bill ν) ≤ charge (y-x) (ModuleSAT.bill μ) := by
  have he := h (ModuleSAT.bill ν - ModuleSAT.bill μ)
    (fun _ _ hle => bill_diff h' hle) (by simp [ModuleSAT.bill])
  rw [charge_sub,charge_sub] at he
  rw [charge_diff,charge_diff]
  linarith

theorem site_support (hx : 0 ≤ x) (hy : 0 ≤ y) (h : Freer x y ∨ Freer y x) :
    -charge (y-x) (bill (site x)) ≤ (site y).E hsize - (site x).E hsize := by
  obtain ⟨s,hs,he⟩ := site_mean hx hy hsize
  rw [he,neg_le_neg_iff]
  have hn := path_nn hx hy hs
  rcases h with h|h
  · exact h.bill ((h.path_le hs.1.le).site_le hx hn)
  have hh := h.bill ((h.le_path hs.1.le).site_le hn hx)
  rw [charge_diff,charge_diff] at hh
  change charge _ (bill _) ≤ _
  rw [charge_diff,charge_diff]
  linarith

end
end ModuleSAT

