module
public import ModuleSAT.Variation

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  {p q : Dist X} {r : Dist Y} {a b c s t u ε δ : ℝ} {n m k l d j : ℕ}

abbrev Histogram (X : Type) [Fintype X] (n : ℕ) :=
  {z : X → Fin (n+1) // ∑ x, (z x).val = n}

def empiricalLaw [NeZero n] (z : Histogram X n) : Dist X :=
  ⟨fun x => ((z.val x).val:ℝ) / n,fun _ => by positivity,by
    rw [← sum_div,← Nat.cast_sum,z.property]
    exact div_self (by exact_mod_cast NeZero.ne n)⟩

theorem histogram_exists (p : Dist X) (n : ℕ) :
    ∃ z : Histogram X n, ∀ x, ⌊(n:ℝ)*p x⌋₊ ≤ (z.val x).val := by
  classical
  obtain ⟨x₀,_⟩ := p.positive
  let f (x) := ⌊(n:ℝ)*p x⌋₊
  have hf : ∑ x, f x ≤ n := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_sum]
    exact (sum_le_sum (fun x _ => Nat.floor_le (mul_nonneg (Nat.cast_nonneg n)
      (p.nn x)))).trans_eq (by rw [← Finset.mul_sum,p.one,mul_one])
  let g (x) := f x + if x = x₀ then n - ∑ i, f i else 0
  have hg : ∑ x, g x = n := by
    simp [g,sum_add_distrib,Nat.add_sub_of_le hf]
  have hl (x) : g x ≤ n :=
    (single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (mem_univ x)).trans_eq hg
  exact ⟨⟨fun x => ⟨g x,Nat.lt_succ_iff.mpr (hl x)⟩,hg⟩,fun _ => Nat.le_add_right ..⟩

theorem histogram_near (p : Dist X) (n : ℕ) [NeZero n] :
    ∃ z : Histogram X n, Near p (empiricalLaw z) (2 * Fintype.card X / n) := by
  obtain ⟨z,hz⟩ := histogram_exists p n
  let q := empiricalLaw z
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have he (x) : |p x - q x| ≤ q x - p x + 2/(n:ℝ) := by
    have hh := Nat.lt_floor_add_one ((n:ℝ)*p x)
    have hc : (⌊(n:ℝ)*p x⌋₊:ℝ) ≤ (z.val x).val := by exact_mod_cast hz x
    change |p x - ((z.val x).val:ℝ)/n| ≤ ((z.val x).val:ℝ)/n - p x + 2/n
    rw [abs_le]
    constructor <;> field_simp <;> linarith
  have hv : variation p q ≤ 2 * Fintype.card X / n := by
    refine (sum_le_sum fun x _ => he x).trans_eq ?_
    rw [sum_add_distrib,sum_sub_distrib,q.one,p.one,sum_const,card_univ,nsmul_eq_mul]
    ring
  refine ⟨z,by positivity,?_⟩
  intro b hb f hf
  exact ((variation_near p q).bound hb hf).trans (mul_le_mul_of_nonneg_left hv hb)

end
end ModuleSAT

