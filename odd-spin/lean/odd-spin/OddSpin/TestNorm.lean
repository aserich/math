module
public import OddSpin.Leading

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Uniform errors stable under approximation in mean

An exceptional set of small measure need not stay small conditionally
on the old tree. We integrate against an arbitrary old test, separating
the uniform tolerance from the exceptional mass. -/

open Moment OneStep Set
variable {ms : List ℝ} {k n j : ℕ} {T : Shape} {F : Observable}
  {v : Shape → ℝ} {A : Team} {a b δ E : ℝ}

def radius (n : ℕ) (v : Shape → ℝ) := ∫ T, |v T| ∂law n

lemma rad_nn (n : ℕ) (v : Shape → ℝ) : 0 ≤ radius n v :=
  integral_nonneg fun _ => abs_nonneg _

lemma rad_preserve (hv : Test v) (hl : k≤n) :
    radius n (fun T => v (pick k id T)) = radius k v := by
  have h := initial hl
  unfold radius
  rw [← h.map_eq,integral_map h.measurable.aemeasurable hv.abs.meas.aestronglyMeasurable]

lemma still_bound (hf : Known ms F) (hδ : 0 ≤ δ) (he : 0 ≤ E)
    (hb : ∀ l B, smallSet l B → B.card = A.card+j →
      ∀ w, Test w → (∀ U, |w U| ≤ 1) →
        |pairU l w (F l B)| ≤ δ*radius l w + E)
    (hn : 0<n) (hs : smallSet n A) (hv : Test v) (hw : ∀ T, |v T| ≤ 1) :
    |pairU n v (coef F j n A)| ≤ cap j n 0 * (δ*radius n v + E) := by
  induction j generalizing n A v with
  | zero => simpa [coef,cap] using hb n A hs rfl v hv hw
  | succ j ih =>
    rw [pair_coef,pair_step hn hv (hf.coef j) hs,abs_mul,abs_of_pos (by positivity : 0 < ((j:ℝ)+1)⁻¹)]
    have hc := add_nonneg (mul_nonneg hδ (rad_nn n v)) he
    refine coeff_count A hc (fun i hi => ?_) ?_
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (cap_more j n _) hc)
      apply ih _ hn (oldSmall hs hi) hv hw
      intro l B hB hB'
      rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hi).2] at hB'
      exact hb l B hB (by omega)
    · have hl := initial (Nat.le_succ n)
      rw [← rad_preserve hv (Nat.le_succ n)]
      apply ih _ (Nat.succ_pos _) (insert_small hs) (hv.comp hl.measurable) (fun T => hw _)
      intro l B hB hB'
      rw [new_card hs] at hB'
      exact hb l B hB (by omega)

def overflow (δ : ℝ) (u v : ℝ → ℝ) :=
  ∫ t, max (|u t-v t|-δ) 0 ∂Replica.unit

lemma ov_nn (δ : ℝ) (u v : ℝ → ℝ) : 0 ≤ overflow δ u v :=
  integral_nonneg fun _ => le_max_right _ _

lemma Test.overflow {Ω : Type} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (h : Test f) (h' : Test g) (δ : ℝ) :
    Test (fun t => max (|f t-g t|-δ) 0) := by
  obtain ⟨r,hr⟩ := h.bd
  obtain ⟨s,hs⟩ := h'.bd
  refine ⟨((continuous_abs.measurable.comp (h.meas.sub h'.meas)).sub measurable_const).max
    measurable_const,max (r+s-δ) 0,fun t => ?_⟩
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le_max (sub_le_sub ((abs_sub _ _).trans (add_le_add (hr t) (hs t))) le_rfl) le_rfl

lemma pair_test {x : Box forest} (hx : Bdd x b) : Test (Moment.pair x) :=
  ⟨hx.pair_meas,b,hx.pair_bd⟩

lemma test_dist (x y z : Spin ms) (hm : Allowed ms) (k : ℕ)
    (hs : smallSet n A) (hi : A.card = 2)
    (hv : Test v) (hw : ∀ T, |v T| ≤ 1) :
    |pairU n v (contrast x y z k n A)| ≤
      δ*radius n v + overflow δ (Moment.pair (vec z)) (Moment.pair (vec y)) := by
  let L := fun T => pick A.card (listOf A) T 0 1
  have hl : MeasurePreserving L (law n) Replica.unit := by
    have hh := list_law hs
    rw [hi] at hh
    unfold L
    rw [hi]
    exact two_paths.comp hh
  let g := fun t => max (|Moment.pair (vec z) t - Moment.pair (vec y) t|-δ) 0
  have hg : Test g := (pair_test (vec_cube z)).overflow (pair_test (vec_cube y)) δ
  have he : overflow δ (Moment.pair (vec z)) (Moment.pair (vec y)) =
      ∫ T, g (L T) ∂law n := by
    change (∫ t, g t ∂Replica.unit) = _
    rw [← hl.map_eq,integral_map hl.measurable.aemeasurable hg.meas.aestronglyMeasurable]
  rw [he,radius,← integral_const_mul,← integral_add (hv.abs.int _ |>.const_mul δ)
    ((hg.comp hl.measurable).int _),pairU]
  refine (abs_integral_le_integral_abs).trans (integral_mono_ae
    ((hv.mul (contrast_known _ _ _ _ n A hs).test).abs.int _) ?_ ?_)
  · exact ((hv.abs.int _).const_mul _).add ((hg.comp hl.measurable).int _)
  filter_upwards [valid_ae n] with T ht
  rw [contrast_mark x y z hm k hs (i:=0) hi ht,abs_mul,abs_mul]
  have hb := obs_le x signs (old_le signs k) n A T
  let d := |Moment.pair (vec z) (L T) - Moment.pair (vec y) (L T)|
  change |v T| * (_ * d) ≤ δ * |v T| + max (d - δ) 0
  refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) hb) (abs_nonneg _)).trans ?_
  nlinarith only [hw T,abs_nonneg (v T),le_max_left (d-δ) 0,le_max_right (d-δ) 0]


end
end OddSpin.Layer
