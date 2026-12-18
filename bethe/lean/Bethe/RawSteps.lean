module
public import Bethe.Network

@[expose] public section
namespace Bethe.Net
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}


/-! It suffices to check reversal on adjacent pairs. For n steps
insert a holding move at every vertex, divide by the number of paths,
and use monotone convergence. This works at infinite mean degree. -/

variable {n : ℕ}

def hood (a : Net c W) (i : ℕ) := insert i (a.near i)
theorem self (a : Net c W) (i : ℕ) : i ∈ a.hood i := mem_insert_self _ _
theorem reverse : j ∈ a.hood i ↔ i ∈ a.hood j := by
  simp only [hood,mem_insert]
  exact ⟨fun h => h.imp Eq.symm (a.sym _ _),fun h => h.imp Eq.symm (a.sym _ _)⟩
theorem mhood (i : ℕ) : Measurable fun a : Net c W => a.hood i :=
  meas_discrete (insert i) (mnear i)
theorem Iso.closed' (E : Iso a b) (hi : i ∈ E.dom) (h : j ∈ a.hood i) : j ∈ E.dom := by
  rcases mem_insert.mp h with rfl|e
  · exact hi
  · exact E.closed _ hi _ e

theorem Iso.hood (E : Iso a b) (hi : i ∈ E.dom) :
    (a.hood i).image E.e = b.hood (E.e i) := by
  rw [Net.hood,Net.hood,image_insert,E.adj i hi]

def paths (a : Net c W) (f : ℕ → ℝ≥0∞) : ℕ → ℕ → ℝ≥0∞
  | 0,i => f i
  | n+1,i => ∑ j ∈ a.hood i, paths a f n j

theorem mpaths {f : Net c W → ℕ → ℝ≥0∞}
    (h : ∀ i, Measurable fun a => f a i) (n i : ℕ) :
    Measurable fun a : Net c W => a.paths (f a) n i := by
  induction n generalizing i with
  | zero => exact h _
  | succ n ih =>
    simp only [paths]
    exact meas_sum (mhood i) ih

theorem Iso.paths_eq (E : Iso a b) (hi : i ∈ E.dom)
    {f g : ℕ → ℝ≥0∞} (he : ∀ j ∈ E.dom, f j = g (E.e j)) (n : ℕ) :
    a.paths f n i = b.paths g n (E.e i) := by
  induction n generalizing i with
  | zero => exact he _ hi
  | succ n ih =>
    rw [paths,paths,← E.hood hi,sum_image (E.inj.mono (show (↑(a.hood i) : Set ℕ) ⊆ E.dom
      from fun _ h => E.closed' hi h))]
    exact sum_congr rfl fun _ hj => ih (E.closed' hi hj)

theorem last_step (a : Net c W) (f : ℕ → ℝ≥0∞) (n i : ℕ) :
    a.paths (fun j => ∑ k ∈ a.hood j, f k) n i = a.paths f (n+1) i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [paths,paths]
    exact sum_congr rfl fun _ _ => ih _

def mult (a : Net c W) (n i j : ℕ) := a.paths (fun k => if k = j then 1 else 0) n i

theorem expand (a : Net c W) (f : ℕ → ℝ≥0∞) (n i : ℕ) :
    a.paths f n i = ∑' j, a.mult n i j * f j := by
  induction n generalizing i with
  | zero =>
    simp [mult,paths,ite_mul]
  | succ n ih =>
    simp only [paths,mult,Finset.sum_mul]
    simp_rw [ih]
    exact (Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)).symm

theorem mult_symm (a : Net c W) (n i j : ℕ) : a.mult n i j = a.mult n j i := by
  induction n generalizing i j with
  | zero => simp [mult,paths,eq_comm]
  | succ n ih =>
    change (∑ k ∈ a.hood i, a.mult n k j) = a.paths _ (n+1) _
    rw [← last_step,expand]
    simp only [sum_ite_eq']
    simp_rw [← reverse (i:=i)]
    rw [tsum_eq_sum (s:=a.hood i) (fun k hk => by simp [hk])]
    exact sum_congr rfl fun k hk => by simp [ih k j,hk]

theorem finite_mult (a : Net c W) (n i j : ℕ) : a.mult n i j ≠ ∞ := by
  induction n generalizing i with
  | zero => simp [mult,paths];split <;> simp
  | succ n ih =>
    change (∑ k ∈ a.hood i, a.mult n k j) ≠ ∞
    exact ENNReal.sum_ne_top.mpr fun _ _ => ih _

theorem mmult (n i j : ℕ) : Measurable fun a : Net c W => a.mult n i j :=
  mpaths (f:=fun _ k => if k = j then 1 else 0) (fun _ => measurable_const) n i

theorem Iso.mult_eq (E : Iso a b) (hi : i ∈ E.dom) (hj : j ∈ E.dom) (n : ℕ) :
    a.mult n i j = b.mult n (E.e i) (E.e j) :=
  E.paths_eq hi (fun _ hk => by simp only [E.inj.eq_iff hk hj]) n

theorem mult_step (hj : j ∈ a.hood i) : a.mult n j k ≤ a.mult (n+1) i k :=
  single_le_sum (f:=fun l => a.mult n l k) (fun _ _ => bot_le) hj

theorem mult_mono (a : Net c W) (i j : ℕ) : Monotone fun n => a.mult n i j :=
  monotone_nat_of_le_succ fun _ => mult_step (a.self i)

theorem mult_pos (h : a.Reach i j) : ∀ᶠ n in atTop, 0 < a.mult n i j := by
  induction h with
  | refl =>
    refine Eventually.of_forall fun n => lt_of_lt_of_le ?_ (a.mult_mono _ _ (Nat.zero_le n))
    simp [mult,paths]
  | @tail j k _ h ih =>
    obtain ⟨r,hr⟩ := ih.exists
    filter_upwards [eventually_ge_atTop (r+1)] with n hn
    refine lt_of_lt_of_le ?_ (a.mult_mono _ _ hn)
    change 0 < a.mult (r+1) i k
    rw [mult_symm] at hr ⊢
    exact hr.trans_le (mult_step (mem_insert_of_mem (a.sym _ _ h)))

end
end Bethe.Net
