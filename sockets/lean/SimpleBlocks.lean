import SimpleBits
open OnePool OnePool.Erasure Selection Sockets Finset Filter Real MeasureTheory Topology
noncomputable section
namespace Codes.Simple
variable {ε : ℝ}

def failure (h : ε ∈ Probability) (n : ℕ) (σ : Matching n 6) :=
  (eraseMask h n 2).E (fail bits36 checks σ)

def block (h : ε ∈ Probability) (n : ℕ) :=
  (restricted bits36 checks n).E (failure h n)

theorem block_low (h : ε ∈ Probability) (he : ε < threshold) :
    Tendsto (block h) atTop (𝓝 0) := by
  apply at_zero bits36 checks (failure h)
  · exact fun n σ => (atoms _).positive (fun s => (fail_bounded bits36 checks σ s).1)
  exact (OnePool.Erasure.Statement.regular h).2.2.2.2.1 he |>.2

theorem block_high (h : ε ∈ Probability) (he : threshold < ε) :
    Tendsto (block h) atTop (𝓝 1) := by
  have ht := ((OnePool.Erasure.Statement.regular h).2.2.2.2.2 he).2.2
  have hc : Tendsto (fun n => (Selection.Dist.uniform (Matching n 6)).E
      (fun σ => 1 - failure h n σ)) atTop (𝓝 0) := by
    simp only [Selection.Dist.sub,Selection.Dist.const]
    simpa using! (show Tendsto (fun n => 1 - blockError bits36 checks h n)
      atTop (𝓝 (1-1)) from ht.const_sub 1)
  have hl := at_zero bits36 checks (fun n σ => 1 - failure h n σ)
    (fun n σ => sub_nonneg.mpr (((eraseMask h n 2).mono
      (fun s => (fail_bounded bits36 checks σ s).2)).trans_eq ((eraseMask h n 2).const 1))) hc
  simp only [Selection.Dist.sub,Selection.Dist.const] at hl
  simpa using! hl.const_sub 1

theorem regular_simple (h : ε ∈ Probability) :
    Tendsto (entropySimple bits36 checks (data h)) atTop (𝓝 (maximum ε)) ∧
    (ε < threshold → Tendsto (bitError_simple bits36 checks h) atTop (𝓝 0) ∧
      Tendsto (block h) atTop (𝓝 0)) ∧
    (threshold < ε → Tendsto (bitError_simple bits36 checks h) atTop
      (𝓝 (ε * Erasure.response (best ε)^3 / 2)) ∧ Tendsto (block h) atTop (𝓝 1)) :=
  ⟨entropy_transfer _ _ _ (fun _ => bec_sym h) (regular_limit h),
    fun he => ⟨below_tie h he,block_low h he⟩,
    fun he => ⟨bits_above_simple h he,block_high h he⟩⟩
end Codes.Simple
