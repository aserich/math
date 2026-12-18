module
public import Profiles.Repeated
public import Profiles.Dilution

@[expose] public section
namespace Profiles
open Real Finset Filter Topology
noncomputable section
open Sockets Selection
variable {X Y I J A B T U S Q : Type} {a b c d : ℝ} {k m n : ℕ}
variable [Fintype Q]

variable {s : ℝ} [DecidableEq T]
variable {Z : Type} {L : Filter Z} {G H : Z → Experiment T Q b}
  {P : Population T Q b} {size : Z → ℝ} {hs : ∀ z, 0 < size z}
variable [Nonempty Q] [Fintype T]
variable {B : ℕ → Packet T Q b} {hb : ∀ n, (B n).active} {M : ℝ}

omit [Nonempty Q] in
theorem Population.slack (P : Population T Q b) :
    ∃ M : ℝ, 0 < M ∧ ∀ l, 1 < M * P.left.quota l := by
  let f := fun l => 1 / P.left.quota l
  have hn (l) : 0 ≤ f l := div_nonneg zero_le_one (P.pos l).le
  refine ⟨(∑ l, f l) + 1,add_pos_of_nonneg_of_pos (sum_nonneg fun l _ => hn l) zero_lt_one,
    fun l => (div_lt_iff₀ (P.pos l)).mp ?_⟩
  exact lt_add_of_le_of_pos (single_le_sum (f := f) (fun i _ => hn i) (mem_univ l)) zero_lt_one

theorem quota_bound (e : ∀ n, (B n).pop P.ge (hb n) (scale_pos n) = P.rounded n)
    (hM : 0 < M) (h : ∀ l, 1 < M * P.left.quota l) (n) (l : T) :
    (count (B n).t l:ℝ) / (scale n + M) < P.left.quota l := by
  have he : ((B n).left (scale_pos n)).quota l = (P.rounded n).left.quota l :=
    congrArg (fun p => p.left.quota l) (e n)
  rw [Packet.left_quota,rounded_eq] at he
  rw [div_lt_iff₀ (add_pos (scale_pos n) hM),mul_add]
  rw [budget,div_left_inj₀ (scale_pos n).ne'] at he
  rw [he,target,Nat.cast_succ,mul_comm _ (scale n),mul_comm _ M]
  exact add_lt_add_of_le_of_lt (unit_le _ (P.pos l).le) (h l)
where
  rounded_eq : (P.rounded n).left.quota l = budget n (P.left.quota l) :=
    P.left.quota_pad n (g := fun j => P.blankOwner j (P.residual n j)) (fun _ => rfl) l

def expandSeq (B : ℕ → Packet T Q b) (M : ℝ) (size : Z → ℝ) (w : ℕ × Z) :=
  (B w.1).copies (pieces M size w)

theorem converge_grid (e : ∀ n, (B n).pop P.ge (hb n) (scale_pos n) = P.rounded n)
    (hM : 0 < M) (h : Tendsto size L atTop) :
    Approaches (expandSeq B M size) (fun w => hs w.2) (atTop.curry L) P := by
  have hu : Tendsto (fun n => (B n).pop P.ge (hb n) (scale_pos n)) atTop (𝓝 P) :=
    P.rounded_conv.congr' (.of_forall fun n => (e n).symm)
  exact ⟨repeated (hs := hs) scale_pos (fun n => (B n).a) P.left
    (Population.left_ct.continuousAt.tendsto.comp hu) (pieces_ratio hM h hs),
    repeated (hs := hs) scale_pos (fun n => (B n).r) P.right
    (Population.right_ct.continuousAt.tendsto.comp hu) (pieces_ratio hM h hs)⟩

end
end Profiles

