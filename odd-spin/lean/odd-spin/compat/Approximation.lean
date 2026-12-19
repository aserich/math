-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Optional

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


namespace Fusion

open PartOneProof.Kernel

open Batch Counts

variable {A α : Type} [Fintype α] {r : ℝ} {d : ℝ≥0}

lemma sample_length_const (P : FiniteLaw α) (H : List α → ℝ) (k : ℕ) {β : Type}
    [Fintype β] (Q : FiniteLaw β) :
    sampling Q k (fun ys => sampling P ys.length H) = sampling P k H := by
  apply sub_eq_zero.mp
  rw [← samp_const Q k (sampling P k H),← samp_sub]
  exact abs_nonpos_iff.mp (samp_bound _ _ (by intro xs h; rw [h]; simp))

theorem approx_regular (P : FiniteLaw α) (f : α → A) (hr : 0 < r) (hs : r ≤ 1)
    (n : ℕ) (hn : 0 < n) (hd : r*n = (d:ℝ))
    {G : List A → ℝ} {B : ℝ} (h : Regular G B) :
    |((optional P f hr hs).rep n).avg G - randomLength d P (fun z => G (z.map f))| ≤
      2*B*n*r^2 := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let t : ℝ≥0 := ⟨r, hr.le⟩
  have he : t*n = d := NNReal.eq (by rw [NNReal.coe_mul,NNReal.coe_natCast]; exact hd)
  have hc := poisson_site (List.toFinset_finRange n) (List.nodup_finRange n)
    (r := t) hs (lift_regular P _ (h.map f) (β := Fin n))
  rw [Fintype.card_fin,he,randomLength] at hc
  simp_rw [sample_length_const] at hc
  rw [sampler_value]
  exact hc

lemma center {G : List A → ℝ} {B : ℝ} (hb : 0 ≤ B)
    (ho : Sym G) (hg : Lips G B) : Regular (fun xs => G xs-G []) B := by
  refine ⟨hb,fun h => by rw [ho h],?_,sub_self _⟩
  intro a xs
  rw [sub_sub_sub_cancel_right]
  exact hg _ _

lemma int_order {G : List A → ℝ} {B : ℝ} (hb : 0 ≤ B)
    (ho : Sym G) (hg : Lips G B) (P : FiniteLaw α) (f : α → A) (d : ℝ≥0) :
    Integrable (fun k => sampling P k (fun z => G (z.map f))) (poissonMeasure d) := by
  have hi := (((center hb ho hg).map f).integrable d P).add (integrable_const (G []))
  simp only [Pi.add_def,samp_sub,samp_const,sub_add_cancel] at hi
  exact hi

theorem approx_batch (P : FiniteLaw α) (f : α → A) (hr : 0 < r) (hs : r ≤ 1)
    (n : ℕ) (hn : 0 < n) (hd : r*n = (d:ℝ))
    {G : List A → ℝ} {B : ℝ} (hb : 0 ≤ B) (ho : Sym G) (hg : Lips G B) :
    |((optional P f hr hs).rep n).avg G - randomLength d P (fun z => G (z.map f))| ≤
      2*B*n*r^2 := by
  have h := approx_regular P f hr hs n hn hd (center hb ho hg)
  rw [avg_sub,avg_const,randomLength] at h
  simp_rw [samp_sub,samp_const] at h
  rw [integral_sub (int_order hb ho hg P f d) (integrable_const _),
    integral_const,probReal_univ,one_smul,sub_sub_sub_cancel_right] at h
  exact h

end Fusion

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
