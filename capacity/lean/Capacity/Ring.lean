module

public import Capacity.Propagation

/-! Termination on a finite cyclic chain. -/
@[expose] public section
namespace Capacity
open Real Finset
noncomputable section

structure Band where
  w : ℕ
  L : ℕ
  hw : 0 < w
  hL : w ≤ L

namespace Band
variable (F : Band)
instance nzW : NeZero F.w := ⟨F.hw.ne'⟩
instance nzL : NeZero F.L := ⟨(F.hw.trans_le F.hL).ne'⟩
abbrev Z := Fin F.L
abbrev J := Fin F.w
def center (z : F.Z) (j : F.J) : F.Z := z + j.castLE F.hL
def source (z : F.Z) (j : F.J) : F.Z := z - j.castLE F.hL
def free (z : F.Z) := z.val + F.w < F.L
instance freeDec : DecidablePred F.free := fun _z ↦ Nat.decLt _ _

@[simp] theorem center_source (z : F.Z) (j : F.J) : F.center (F.source z j) j = z := by
  simp [center,source]
@[simp] theorem source_center (z : F.Z) (j : F.J) : F.source (F.center z j) j = z := by
  simp [source,center]

theorem center_val (z : F.Z) (j : F.J) (hz : F.free z) :
    (F.center z j).val + 1 = z.val+1+j.val := by
  unfold center
  unfold free at hz
  rw [Fin.val_add_eq_of_add_lt (by rw [Fin.val_castLE];omega),Fin.val_castLE]
  omega

theorem source_val (z : F.Z) (j : F.J) (hz : F.free (F.source z j)) :
    (F.source z j).val + 1 = z.val+1-j.val := by
  have he := F.center_val _ j hz
  rw [center_source] at he
  omega

theorem public_count : Fintype.card {z : F.Z // ¬F.free z} = F.w := by
  let e : {z : F.Z // ¬F.free z} ≃ Fin F.w := {
    toFun := fun z ↦ ⟨z.1.val - (F.L-F.w),by
      have hh := z.2
      unfold free at hh
      have ht := F.hL
      omega⟩
    invFun := fun j ↦ ⟨⟨F.L-F.w+j.val, by have := F.hL;omega⟩, by
      unfold free;dsimp;have := F.hL;omega⟩
    left_inv := by
      intro z
      apply Subtype.ext
      apply Fin.ext
      have hh := z.2
      unfold free at hh
      dsimp
      omega
    right_inv := by
      intro j
      apply Fin.ext
      dsimp;omega }
  rw [Fintype.card_congr e,Fintype.card_fin]

end Band

namespace Layout
variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Layout ι)
  (Q : Ch P.Visible) (F : Band)

def ringBack (μ : F.Z → Messages ι) (z : F.Z) : Messages ι :=
  average F.w fun j ↦ μ (F.source z j)

def ringForth (x : F.Z → Messages ι) (z : F.Z) : Messages ι :=
  average F.w fun j ↦ receive (x (F.center z j))

def ring : ℕ → F.Z → Messages ι
  | 0 => fun z ↦ if F.free z then Hbot ι else Htop ι
  | t+1 => fun z ↦ if F.free z then
    P.send Q (ringForth F (ringBack F (ring t)) z) else Htop ι

abbrev toRow (t : ℕ) := ringBack F (P.ring Q F t)
abbrev toSite (t : ℕ) := ringForth F (P.toRow Q F t)

theorem ring_public (t : ℕ) (z : F.Z) (hz : ¬ F.free z) :
    P.ring Q F t z = Htop ι := by
  cases t <;> simp [ring,hz]

theorem ring_succ (t : ℕ) (z : F.Z) (hz : F.free z) :
    P.ring Q F (t+1) z = P.send Q (P.toSite Q F t z) := by
  rw [ring];dsimp only;rw [ite_eq_left hz]

theorem wall_le_ring (t : ℕ) (z : F.Z) :
    P.wall Q F.w t (z.val+1) ≤ P.ring Q F t z := by
  induction t generalizing z with
  | zero =>
    rw [wall];dsimp only
    rw [ite_eq_right (Nat.succ_ne_zero _)]
    exact bot_le _
  | succ t ih =>
    by_cases hz : F.free z
    · rw [P.private_update Q F.w t _ (Nat.succ_pos _),P.ring_succ Q F t _ hz]
      apply P.send_mono
      apply average_mono
      intro j
      apply receive_mono
      apply average_mono
      intro k
      by_cases hh : F.free (F.source (F.center z j) k)
      · have ht := ih (F.source (F.center z j) k)
        rw [F.source_val _ _ hh,F.center_val z j hz] at ht
        exact ht
      rw [P.ring_public Q F _ _ hh]
      exact le_top _
    rw [P.ring_public Q F _ _ hz]
    exact le_top _

theorem ring_entry {δ : ℝ} {J T : ℕ}
    (hs : P.Steps δ F.w F.L J T) (hm : P.Meets Q δ)
    (z : F.Z) (i : ι) (q : Bool) :
    (P.ring Q F T z i q).Z ≤ 2*((31:ℝ)⁻¹)^2 :=
  (Ch.Z_anti ((P.wall_space Q F.w T z.isLt i q).trans
    (P.wall_le_ring Q F T z i q))).trans (P.propagate Q F.w hs hm i q)

end Layout
end
end Capacity

