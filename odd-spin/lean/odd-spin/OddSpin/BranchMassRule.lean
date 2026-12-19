module
public import OddSpin.InsertTest

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Cancellation of attachment and density-normalization terms -/

variable {X : Type} {ms : List ℝ} {n : ℕ} {u m : ℝ} {S : Team} {T : Shape}

def extra (x : Tower X ms) (n : ℕ) (T : Shape) (u : ℝ) (S : Team)
    (f : ℕ → X → ℝ) (v : X → ℝ) := fresh n T (extension x n u S f v)

lemma extra_rule (x : Tower X (m::ms)) (f : ℕ → X → ℝ) (v : X → ℝ)
    (h : Valid n T) (hu : 0 ≤ u) (hle : u ≤ m)
    (hm : Allowed (m::ms)) (hs : group n T u S) :
    extra x n T u S f v =
      (mean x v * test x T S f) * ((parts T m S).card*m - u) +
      ∑ A ∈ parts T m S, rest x T S f A * (kids x).avg (fun a => extra a n T m A f v) := by
  let P := parts T m S
  let ind := fun A U => yes (joins n U m A)
  let w U := yes (joins n U u S) - ∑ A ∈ P, ind A U
  let g := fun A U => rest x T S f A * (kids x).avg (fun a => extension a n m A f v U)
  let c := mean x v * test x T S f
  have ha : ∀ A ∈ P, smallSet n A := fun _ hA => (group_sub hs).sub (part_sub hA)
  have hi : ∀ A ∈ P, Reads (n+1) (u::m::ms) (ind A) :=
    fun _ hA => reads_joins (ha _ hA) (by simp)
  have hw : Reads (n+1) (u::m::ms) w :=
    (reads_joins (group_sub hs) List.mem_cons_self).sub (Reads.sum hi)
  have hg : ∀ A ∈ P, Reads (n+1) (u::m::ms) (g A) := by
    intro A hA
    exact ((Reads.avg (P:=kids x) (p:=fun a => extension a n m A f v)
      (fun a => ext_reads a f v (ha _ hA))).scale _).grow le_rfl
        (fun _ hh => List.mem_cons_of_mem _ hh)
  unfold extra
  rw [fresh_congr (g:=fun U => c*w U + ∑ A ∈ P, g A U)
    (fun i _ t ht => attach x f v h (h.add_valid i ht) (add_agrees le_rfl) hle hm (group_sub hs)),
    fr_add T (hw.scale c) (Reads.sum hg),fresh_scale,fr_sum T hg]
  congr 1
  · congr 1
    unfold w
    rw [fr_sub T (reads_joins (group_sub hs) List.mem_cons_self) (Reads.sum hi),
      fresh_group h ⟨hu,hle.trans hm.head⟩ hs,fr_sum T hi,
      Finset.sum_congr (s₂:=P) rfl (g:=fun A => (A.card:ℝ)-m)
        (fun _ hA => fresh_group h ⟨hu.trans hle,hm.head⟩ (child_group h hs hle hA)),
      Finset.sum_sub_distrib,(covers h hm.head (group_sub hs)).card,Finset.sum_const,nsmul_eq_mul]
    unfold P; ring
  refine Finset.sum_congr rfl fun A hA => ?_
  unfold g
  rw [fresh_scale,fr_avg T (kids x) (p:=fun a => extension a n m A f v)
    (fun a => ext_reads a f v (ha A hA))]


end
end OddSpin.Layer
