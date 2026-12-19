module

public import Capacity.Ring
public import Capacity.SiteZ

/-! Uniform double exponential bound, including the public sections. -/
@[expose] public section
namespace Capacity
noncomputable section

def tailZ (s : ℕ) : ℝ := (1/128)*(1/2:ℝ)^(15^s)

theorem tailZ_pos (s : ℕ) : 0 < tailZ s := by unfold tailZ; positivity

theorem tailZ_step (s : ℕ) : (31*tailZ s)^15 ≤ tailZ (s+1) := by
  unfold tailZ
  rw [← mul_assoc,mul_pow,pow_succ (15:ℕ),pow_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

namespace Layout
variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Layout ι)
  (Q : Ch P.Visible) (F : Band)

theorem row_bound {t : ℕ} {r : ℝ}
    (h : ∀ z i q,(P.ring Q F t z i q).Z ≤ r) (z : F.Z) (i : ι) (q : Bool) :
    (P.toRow Q F t z i q).Z ≤ r := by
  unfold toRow ringBack average
  rw [Ch.Z_mix]
  exact FD.le _ fun j ↦ h _ _ _

theorem site_bound {t : ℕ} {r : ℝ}
    (h : ∀ z i q,(P.ring Q F t z i q).Z ≤ r) (z : F.Z) (i : ι) (q : Bool) :
    (P.toSite Q F t z i q).Z ≤ 31*r := by
  unfold toSite ringForth average
  rw [Ch.Z_mix]
  exact FD.le _ fun _ ↦ Row.upper _ (P.row_bound Q F h _ i) _

theorem decay {δ : ℝ} {J T : ℕ} (hs : P.Steps δ F.w F.L J T) (hm : P.Meets Q δ)
    (s : ℕ) (z : F.Z) (i : ι) (q : Bool) :
    (P.ring Q F (T+s) z i q).Z ≤ tailZ s := by
  induction s generalizing z i q with
  | zero =>
    exact (P.ring_entry Q F hs hm z i q).trans (by norm_num [tailZ])
  | succ s ih =>
    by_cases hz : F.free z
    · rw [← Nat.add_assoc,P.ring_succ Q F _ z hz]
      exact (P.send_Z _ _ i q).trans ((pow_le_pow_left₀ (Ch.Z_range _).1
        (P.site_bound Q F ih z i q) 15).trans (tailZ_step s))
    rw [P.ring_public Q F _ z hz]
    exact Ch.Z_full.le.trans (tailZ_pos _).le

end Layout
end
end Capacity

