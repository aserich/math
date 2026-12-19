module
public import OddSpin.JointLimit
public import OddSpin.TapeMass

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Lemma 10.1 for every prescribed tree
An a.e. statement on a finite mesh holds on every attainable tree
because each finite record of branch comparisons has positive mass. -/
open Heat Set Real OneStep Moment
variable {ms ns : List ℝ} {a c δ : ℝ} {i : ℕ} {T U : Shape}

lemma reply_agrees (ha : Tiny a) (c : ℝ) (y : Mark ms)
    (ht : Good (degree i) T) (hu : Good (degree i) U)
    (he : EqualAt (degree i) (mesh ms) T U) :
    Tree.raw (reply c ha y) (degree i) T = Tree.raw (reply c ha y) (degree i) U := by
  rw [raw_return c ha y i ht.1,raw_return c ha y i hu.1]
  exact integral_congr_ae (Eventually.of_forall fun _ => moment_reads _ _ _ _ _ he)

lemma Rises.agrees (s : Rises (0::ms)) (ho : ordered ms) (hs : s.total≤1)
    (hc : 0<c) (ht : Good (degree i) T) (hu : Good (degree i) U)
    (he : EqualAt (degree i) (mesh ms) T U) :
    s.spin c (degree i) T = s.spin c (degree i) U := by
  obtain ⟨y,hy⟩ := s.variance_mark ho hs
  apply tendsto_nhds_unique _ (s.weak_limit ho y hy hc hu)
  apply (s.weak_limit ho y hy hc ht).congr'
  filter_upwards [amp_low hc] with n hn
  rw [early,early,dite_eq_left hn,dite_eq_left hn]
  exact reply_agrees hn.1 _ _ ht hu he

/-- All fixed even orders on every allowed old tree, independent of
the number and spacing of the cuts. -/
theorem Rises.finite_response (s : Rises (0::ms)) (ho : ordered ms) (hs : s.total≤1)
    (hc : 0<c) (ha : Tiny a) (y : Mark ms)
    (he : ∀ t ∈ Ico (0:ℝ) 1, pair (vec y) t = s.up t)
    (ht : Good (degree i) T) :
    |Tree.raw (reply c ha y) (degree i) T - s.spin c (degree i) T| ≤
      c * (2^degree i*8192*a^2) := by
  have hh : ∀ᵐ t ∂Replica.unit, |pair (vec y) t - s.up t| ≤ 0 := by
    filter_upwards [inside_unit] with t hu; rw [he t hu]; simp
  obtain ⟨U,hu,hv,hm⟩ := ht.find_tape (mesh ms)
    ((good_ae _).and (s.near_mark ho hs hc ha ho y le_rfl hh i))
  rw [reply_agrees ha c y hv ht hu,s.agrees ho hs hc hv ht hu] at hm
  simpa only [allowance,zero_pow (by decide : 2≠0),mul_zero,add_zero] using hm

theorem Rises.lipschitz (s : Rises (0::ms)) (z : Rises (0::ns))
    (ho : ordered ms) (hs : s.total≤1) (hn : ordered ns) (hz : z.total≤1)
    (hc : 0<c) (hδ : 0≤δ) (h : ∀ᵐ t ∂Replica.unit, |s.up t-z.up t| ≤ δ)
    (ht : Good (degree i) T) :
    |s.spin c (degree i) T - z.spin c (degree i) T| ≤ c * (2^degree i*64*δ) := by
  obtain ⟨U,hu,hv,hm⟩ := ht.find_tape (mesh ms++mesh ns)
    ((good_ae _).and (s.heat_comparison z ho hs hn hz hc hδ h i))
  rw [s.agrees ho hs hc hv ht (fun r hr => hu r (List.mem_append_left _ hr)),
      z.agrees hn hz hc hv ht (fun r hr => hu r (List.mem_append_right _ hr))] at hm
  simpa only [allowance,zero_pow (by decide : 2≠0),mul_zero,add_zero,zero_add] using hm


end
end OddSpin.Layer
