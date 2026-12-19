module

public import OddSpin.Algebra

@[expose] public section

open Filter Topology
namespace OddSpin.Kernel

noncomputable section

open Join

def copies (ms : List ℝ) (x : Hier ms) : ℕ → Hier ms
  | 0 => unit ms
  | n+1 => fuse ms (copies ms x n) x

theorem unit_copies (ms : List ℝ) (x : Hier ms) (n : ℕ) :
    fuse ms (unit ms) (copies ms x n) = copies ms x n := by
  induction n with
  | zero => exact fuse_unit_unit ms
  | succ n ih => rw [copies, ← fuse_assoc, ih]

theorem copies_add (ms : List ℝ) (x : Hier ms) (n k : ℕ) :
    copies ms x (n+k) = fuse ms (copies ms x n) (copies ms x k) := by
  induction k with
  | zero => rw [Nat.add_zero, copies, fuse_comm, unit_copies]
  | succ k ih => rw [Nat.add_succ]; simp only [copies, ih, fuse_assoc]

def bundle (ms : List ℝ) (x y : Hier ms) (n : Counts) : Hier ms :=
  fuse ms (copies ms x n.1) (copies ms y n.2)

theorem bundle_add (ms : List ℝ) (x y : Hier ms) (n k : Counts) :
    bundle ms x y (n+k) = fuse ms (bundle ms x y n) (bundle ms x y k) := by
  simp only [bundle, Prod.fst_add, Prod.snd_add, copies_add]
  rw [fuse_assoc, fuse_assoc, ← fuse_assoc ms (copies ms x k.1),
     fuse_comm ms (copies ms x k.1),fuse_assoc]

theorem bundle_empty (ms : List ℝ) (x y : Hier ms) : bundle ms x y 0 = unit ms :=
  fuse_unit_unit ms

theorem bundle_succ_left (ms : List ℝ) (x y : Hier ms) (n : Counts) :
    bundle ms x y (n+left) = fuse ms (bundle ms x y n) x := by
  simp only [bundle, left, Prod.fst_add, Prod.snd_add,add_zero,copies]
  rw [fuse_assoc, fuse_comm ms x, fuse_assoc]

theorem bundle_succ_right (ms : List ℝ) (x y : Hier ms) (n : Counts) :
    bundle ms x y (n+right) = fuse ms (bundle ms x y n) y := by
  simp only [bundle, right, Prod.fst_add, Prod.snd_add,add_zero,copies]
  rw [fuse_assoc]

abbrev Roots (ms : List ℝ) := Law (Hier ms)

def Symmetric (ms : List ℝ) (μ : Roots ms) : Prop :=
  ∀ f : Hier ms → ℝ, μ.avg (fun x => f (flip ms x)) = μ.avg f

variable {ms : List ℝ} {μ ν : Roots ms}

theorem symm_unit (ms : List ℝ) : Symmetric ms (unit (0::ms)) := by
  intro f
  simp only [unit_node,Law.point_avg,flip_unit]

theorem Symmetric.fuse_roots (hμ : Symmetric ms μ) (hν : Symmetric ms ν) :
    Symmetric ms (fuse (0::ms) μ ν) := by
  intro f
  simp only [fuse_node,Law.bind₂_avg,flip_fuse]
  have hs (x : Hier ms) := hν (fun y => f (fuse ms (flip ms x) y))
  simp_rw [hs]
  exact hμ (fun x => ν.avg (fun y => f (fuse ms x y)))

theorem Symmetric.copies_roots (hμ : Symmetric ms μ) (n : ℕ) :
    Symmetric ms (copies (0::ms) μ n) := by
  induction n with
  | zero => exact symm_unit ms
  | succ n ih => exact ih.fuse_roots hμ

def lists (ms : List ℝ) (μ ν : Roots ms) (n : Counts) : Roots ms :=
  bundle (0::ms) μ ν n

theorem symmetric_lists (hμ : Symmetric ms μ) (hν : Symmetric ms ν) (n : Counts) :
    Symmetric ms (lists ms μ ν n) :=
  (hμ.copies_roots n.1).fuse_roots (hν.copies_roots n.2)

def star (ms : List ℝ) (μ ν : Roots ms) (n : Counts) : ℝ :=
  (lists ms μ ν n).avg (val ms)

theorem star_two (hμ : Symmetric ms μ) (hν : Symmetric ms ν) (n k : Counts) :
    (lists ms μ ν n).avg (fun x => (lists ms μ ν k).avg
      (fun y => val ms (join ms x y))) = star ms μ ν (n+k) := by
  have he (x : Hier ms) := symmetric_lists hμ hν k (fun y => val ms (fuse ms x y))
  simp only [fuse_flip] at he
  simp_rw [he]
  unfold star lists
  rw [bundle_add, fuse_node, Law.bind₂_avg]

end
end OddSpin.Kernel
