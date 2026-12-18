module
public import Bethe.WiredContinuity

@[expose] public section
namespace Bethe.Net
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W}
variable {r i j k : ℕ} {u z : ℕ → ℕ → ℝ} {s t δ : ℝ}

section
variable {hc : 0 < c} (E : Iso (plain hc a) (plain hc b))

theorem Iso.forward_row (hi : i ∈ E.dom) (hj : j ∈ a.near i) :
    ((a.near i).erase j).image E.e = (b.near (E.e i)).erase (E.e j) := by
  have he : (a.near i).image E.e = b.near (E.e i) := E.adj _ hi
  rw [← he]
  ext k
  constructor
  · intro h
    obtain ⟨l,hl,rfl⟩ := mem_image.mp h
    obtain ⟨hn,h'⟩ := mem_erase.mp hl
    exact mem_erase.mpr ⟨fun hk => hn (E.local_inj hi h' hj hk),mem_image_of_mem _ h'⟩
  intro h
  obtain ⟨hn,h'⟩ := mem_erase.mp h
  obtain ⟨l,hl,rfl⟩ := mem_image.mp h'
  exact mem_image_of_mem _ (mem_erase.mpr ⟨fun he => hn (congrArg E.e he),hl⟩)

theorem Iso.wired (hi : i ∈ E.dom) (hj : j ∈ a.near i) (t : ℝ) (n : ℕ) :
    a.wired t n i j = b.wired t n (E.e i) (E.e j) := by
  induction n generalizing i j with
  | zero =>
    rw [Net.wired,Net.wired,← E.forward_row hi hj,sum_image ((E.local_inj hi).mono
      (show ↑((a.near i).erase j) ⊆ ↑(a.near i) from coe_subset.mpr (erase_subset _ _)))]
    refine congrArg₂ (· + ·) (congrArg (· + t) (E.field _ hi)) (sum_congr rfl fun k hk => ?_)
    exact congrArg (fun y : ℝ => log (1+y)) (E.weight _ hi _ (mem_of_mem_erase hk))
  | succ n ih =>
    rw [Net.wired,Net.wired,← E.forward_row hi hj,sum_image ((E.local_inj hi).mono
      (show ↑((a.near i).erase j) ⊆ ↑(a.near i) from coe_subset.mpr (erase_subset _ _)))]
    refine congrArg₂ (· + ·) (congrArg (· + t) (E.field _ hi)) (sum_congr rfl fun k hk => ?_)
    have he := mem_of_mem_erase hk
    exact congrArg₂ (g c) (E.weight _ hi _ he) (ih (E.closed _ hi _ he) (a.sym _ _ he))

theorem Iso.atWired (hi : i ∈ E.dom) (t : ℝ) :
    a.atWired t i = b.atWired t (E.e i) := by
  have he : (a.near i).image E.e = b.near (E.e i) := E.adj _ hi
  have hh : Set.InjOn E.e ↑(a.near i) := E.local_inj hi
  rw [Net.atWired,Net.atWired,← he,sum_image hh]
  refine congrArg (spin c) (congrArg₂ (· + ·) (congrArg (· + t) (E.field _ hi))
    (sum_congr rfl fun k hk => ?_))
  exact congrArg₂ (g c) (E.weight _ hi _ hk)
    (iInf_congr fun n => E.wired (E.closed _ hi _ hk) (a.sym _ _ hk) t n)

end

/-- A single rule for all laws with the given bounds. -/
def wireRule (W : ℝ) (hc : 0 < c) (ht : 0 ≤ t) : Assign c W where
  val a := a.atWired t
  ok a i := atWired_allowed hc ht a i
  meas i := matWired t i
  agree := by
    intro a b i j h
    obtain ⟨D⟩ := lens_exists W
    obtain ⟨E,hi,hj⟩ := D.isomorphic hc (a,i) (b,j) (funext fun n => h _ _)
    change E.e i = j at hj
    rw [← hj]
    exact E.atWired hi t

def wireTotal (a : Net c W) (t : ℝ) (i : ℕ) :=
  a.b i + t + ∑ j ∈ a.near i, g c (a.w i j) (a.highest t j i)

theorem highest_balance (hc : 0 < c) (ht : 0 ≤ t) (hj : j ∈ a.near i) :
    a.highest t i j + g c (a.w i j) (a.highest t j i) = a.wireTotal t i := by
  rw [highest_eq hc ht _ i j,add_assoc,sum_erase_add _ _ hj];rfl

theorem assigned_highest (hc : 0 < c) (ht : 0 ≤ t) (hj : j ∈ a.near i) :
    ((wireRule W hc ht).put a).u i j = a.highest t i j := by
  change logOdds c (send c (a.w i j) (spin c (a.wireTotal t i)) (spin c (a.wireTotal t j))) = _
  rw [← highest_balance hc ht hj,← highest_balance hc ht (a.sym _ _ hj),
    ← a.flip i j hj,send_eq hc (a.hw _ _).1 (GW.pair_fit hc (a.hw _ _).1 _ _),odds_spin hc]

theorem wire_solution (hc : 0 < c) (ht : 0 ≤ t) (a : Net c W) (r : ℕ) :
    solutionAt t ((wireRule W hc ht).put a,r) := by
  intro i _
  have he : ((wireRule W hc ht).put a).total i + t = a.wireTotal t i := by
    unfold Net.total wireTotal
    rw [add_right_comm]
    refine congrArg₂ (· + ·) rfl (sum_congr rfl fun j hj => ?_)
    exact congrArg (g c (a.w i j)) (assigned_highest hc ht (a.sym i j hj))
  apply obeyAt_iff.mpr
  rw [he]
  refine ⟨rfl,fun j hj => ?_⟩
  change j ∈ a.near i at hj
  change 0 ≤ ((wireRule W hc ht).put a).u i j ∧
    ((wireRule W hc ht).put a).u i j + g c (a.w i j) (((wireRule W hc ht).put a).u j i) = _
  rw [assigned_highest hc ht hj,assigned_highest hc ht (a.sym _ _ hj)]
  exact ⟨highest_nn hc ht a i j,highest_balance hc ht hj⟩

end
end Bethe.Net
