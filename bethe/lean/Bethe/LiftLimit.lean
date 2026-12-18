module
public import Bethe.TreeBound
public import Bethe.BadRoots

@[expose] public section
namespace Bethe.Model
noncomputable section
open Finset Real Graph Filter Topology
open scoped Classical

variable {G : Graph} (M : Model G) {m : ℕ} [NeZero m]

def lifted (σ : G.Sheets m) : Model (G.lift σ) where
  c := M.c
  b := M.b ∘ Prod.fst
  w := M.w ∘ Prod.fst
  hc := M.hc
  hb := fun i => M.hb i.1
  hw := fun i => M.hw i.1

theorem lift_value (σ : G.Sheets m) : (M.lifted σ).bethe = M.bethe :=
  lift_B σ M.hc M.hb M.hw

theorem lift_le (σ : G.Sheets m) : M.bethe ≤ (M.lifted σ).pressure :=
  (M.lift_value σ).symm.trans_le (M.lifted σ).lower_bound

def covers := {x | ∃ n : ℕ, ∃ σ : G.Sheets (n+1), (M.lifted σ).pressure = x}

def L1 (n : ℕ) := (Dist.uniform (G.Sheets (n+1))).E fun σ => |(M.lifted σ).pressure - M.bethe|

def tailProb (δ : ℝ) (n : ℕ) := (Dist.uniform (G.Sheets (n+1))).E fun σ =>
  if δ ≤ |(M.lifted σ).pressure - M.bethe| then (1:ℝ) else 0

theorem L1_nonneg (n : ℕ) : 0 ≤ M.L1 n := Dist.nonneg _ fun _ => abs_nonneg _

theorem mean_lift (n : ℕ) : (Dist.uniform (G.Sheets (n+1))).E (fun σ => (M.lifted σ).pressure) =
    M.L1 n + M.bethe := by
  unfold L1
  simp only [abs_of_nonneg (sub_nonneg.mpr (M.lift_le _)),Dist.sub,Dist.const,sub_add_cancel]

theorem lift_error {R d : ℕ} (hd : G.bounded d) (hr : 0 < R)
    (n : ℕ) (hn : 2*(d+1)^(2*R+6) ≤ n+1) :
    M.L1 n ≤ upperC d M.c * (eps R + G.bad_bound d (2*R+6) / (G.n*(n+1:ℕ))) := by
  have hu (σ : G.Sheets (n+1)) :
      |(M.lifted σ).pressure - M.bethe| ≤
      upperC d M.c * (eps R + (G.lift σ).badN (2*R+6) / (G.n*(n+1:ℕ))) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (M.lift_le σ)),sub_le_iff_le_add',← lift_n σ,← M.lift_value σ]
    exact ((M.lifted σ).finite_upper (lift_bounded σ hd) hr).1
  have hh := (Dist.uniform (G.Sheets (n+1))).mono hu
  rw [Dist.left,Dist.add,Dist.const,Dist.div] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (div_le_div_of_nonneg_right (mean_bad hd hn) (mul_nonneg G.n_pos.le (Nat.cast_nonneg _))))
    (M.upperC_pos d).le)

theorem cover_L1 : Tendsto M.L1 atTop (𝓝 0) := by
  obtain ⟨d,hd⟩ := G.degree_cap
  apply vanishes (C:=upperC d M.c) M.L1_nonneg
  intro R hr
  refine ⟨fun n => G.bad_bound d (2*R+6) / (G.n*(n+1:ℕ)),?_,?_⟩
  · have hn : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    exact tendsto_const_nhds.div_atTop (hn.const_mul_atTop G.n_pos)
  filter_upwards [eventually_ge_atTop (2*(d+1)^(2*R+6))] with n hn
  exact M.lift_error hd hr n (hn.trans (Nat.le_succ _))

theorem cover_probability {δ : ℝ} (hδ : 0 < δ) : Tendsto (M.tailProb δ) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => M.L1 n / δ) atTop (𝓝 0) := by simpa using M.cover_L1.div_const δ
  refine squeeze_zero' (Eventually.of_forall fun n => Dist.nonneg _ fun σ => by split <;> norm_num)
    (Eventually.of_forall ?_) ht
  intro n
  unfold tailProb L1
  rw [le_div_iff₀ hδ,← Dist.right]
  apply Dist.mono
  intro σ
  split
  next h => simpa only [one_mul] using h
  rw [zero_mul];exact abs_nonneg _

theorem cover_inf : M.bethe = sInf M.covers := by
  have hn : M.covers.Nonempty := ⟨_,0,fun _ => Equiv.refl _,rfl⟩
  have hl (x : ℝ) (h : x ∈ M.covers) : M.bethe ≤ x := by
    obtain ⟨_,σ,rfl⟩ := h; exact M.lift_le σ
  have hb : BddBelow M.covers := ⟨M.bethe,fun _ => hl _⟩
  refine le_antisymm (le_csInf hn hl) ?_
  have ht : Tendsto (fun n => M.L1 n + M.bethe) atTop (𝓝 M.bethe) := by
    simpa using M.cover_L1.add_const M.bethe
  apply ge_of_tendsto ht
  filter_upwards with n
  rw [← mean_lift]
  refine ((Dist.uniform (G.Sheets (n+1))).const _).symm.trans_le ?_
  exact Dist.mono _ fun σ => csInf_le hb ⟨n,σ,rfl⟩

/-- Corollary 1a. The uniform law is the product of the independent
permutation choices on the labelled base edges, with n+1 sheets. -/
theorem finite_covers :
    M.bethe ≤ M.pressure ∧ M.bethe = sInf M.covers ∧
    Tendsto M.L1 atTop (𝓝 0) ∧ ∀ δ : ℝ, 0 < δ → Tendsto (M.tailProb δ) atTop (𝓝 0) :=
  ⟨M.lower_bound,M.cover_inf,M.cover_L1,fun _ => M.cover_probability⟩

end
end Bethe.Model
