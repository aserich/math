module
public import Bethe.ProductError

@[expose] public section
namespace Bethe.CM
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.GW

open Model

variable {W c : ℝ} {D : Data W} (K : Fields D) (hc : 0 < c)

def scale (c W : ℝ) := W + log (1+c)
def emptyValue (c : ℝ) (d : ℕ) := ∫ z, log (exp z.val+c) ∂K.kernel d
def noise (c : ℝ) (d : ℕ) (z : Mark W) := freeSite c z.val - emptyValue K c d

theorem site_meas (c W : ℝ) : Measurable (fun z : Mark W => freeSite c z.val) :=
  (measurable_subtype_coe.exp.add measurable_const).log

theorem noise_meas (c : ℝ) (d : ℕ) : Measurable (noise K c d) :=
  (site_meas c W).sub_const _

include hc

theorem site_int (d : ℕ) : Integrable (fun z => freeSite c z.val) (K.kernel d) :=
  int_bound (site_meas c W) (fun z => let h := free_range hc z.property
    (abs_of_nonneg h.1).trans_le h.2)

theorem site_range (d : ℕ) : emptyValue K c d ∈ Set.Icc (0:ℝ) (scale c W) := by
  refine ⟨integral_nonneg (fun z => (free_range hc z.property).1),?_⟩
  have he := integral_mono (site_int K hc d) (integrable_const (scale c W)) fun z =>
    (free_range hc z.property).2
  rw [integral_const,probReal_univ,one_smul] at he
  exact he

omit hc in
theorem range_dist {a b L : ℝ} (ha : a ∈ Set.Icc (0:ℝ) L) (hb : b ∈ Set.Icc (0:ℝ) L) :
    |a-b| ≤ L := abs_le.mpr ⟨by linarith [ha.1,hb.2],by linarith [hb.1,ha.2]⟩

theorem noise_bound (d : ℕ) (z : Mark W) : |noise K c d z| ≤ scale c W :=
  range_dist (free_range hc z.property) (site_range K hc _)

theorem noise_center (d : ℕ) : (∫ z, noise K c d z ∂K.kernel d) = 0 := by
  unfold noise
  rw [integral_sub (site_int K hc d) (integrable_const _),integral_const,probReal_univ,
    one_smul]
  exact sub_self _

theorem shift (d : ℕ) :
    |emptyValue K c d - emptyValue K c 0| ≤ d * scale c W := by
  by_cases hd : d = 0
  · simp [hd]
  exact (range_dist (site_range K hc d) (site_range K hc 0)).trans
    (le_mul_of_one_le_left ((site_range K hc d).1.trans (site_range K hc d).2) (by exact_mod_cast Nat.pos_of_ne_zero hd))

end
end Bethe.CM
