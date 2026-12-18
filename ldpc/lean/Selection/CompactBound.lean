module
public import Selection.CompareCost
public import Selection.Majorant

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {ε : ℝ} {μ ν : Trial Q} {p q : Dist Q}

def delta (p q : Dist Q) := ∑ i, |p i - q i|

theorem delta_nn (p q : Dist Q) : 0 ≤ delta p q := sum_nonneg fun _ _ => abs_nonneg _

theorem delta_pos (h : p ≠ q) : 0 < delta p q := by
  obtain ⟨i,hi⟩ : ∃ i, p i ≠ q i := by
    by_contra! hh
    exact h (Dist.ext hh)
  exact (abs_pos.mpr (sub_ne_zero.mpr hi)).trans_le
    (single_le_sum (f := fun i => |p i - q i|) (fun _ _ => abs_nonneg _) (mem_univ i))

theorem delta_ct : Continuous (Function.uncurry (delta (Q := Q))) :=
  continuous_finsetSum _ fun i _ =>
    (((Dist.continuous_apply i).comp continuous_fst).sub
      ((Dist.continuous_apply i).comp continuous_snd)).abs

theorem dist_modulus {g : Dist Q → ℝ} (hg : Continuous g) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p q, |g p - g q| ≤ ε + C * delta p q := by
  let G := fun z : Dist Q × Dist Q => |g z.1 - g z.2| - ε
  have hG : Continuous G := ((hg.comp continuous_fst).sub (hg.comp continuous_snd)).abs.sub continuous_const
  have hh : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, G z ≤ C * delta z.1 z.2 := by
    refine compact_modulus id (Function.uncurry delta) hG fun x hx =>
      ⟨_,delta_ct,fun z => delta_nn _ _,delta_pos ?_,1,zero_le_one,fun _ => by simp⟩
    intro h
    simp [G,h,he.not_ge] at hx
  obtain ⟨C,hC,h⟩ := hh
  exact ⟨C,hC,fun p q => sub_le_iff_le_add'.mp (h (p,q))⟩

end
end Selection

