module
public import Planting.Names

@[expose] public section
namespace Occupy.Dual
open Finset Filter Topology Real
open scoped Classical
noncomputable section

variable {r s k n m d : ℕ} {G : Graph n m} {E : Finset (Finset (Fin m))}

theorem matrix_sum (n m d k : ℕ) (f : Family m → ℝ) :
    ∑ G ∈ matrix n m d k, f (pack G) = n.factorial * ∑ E ∈ families n m d k, f E := by
  rw [← sum_fiberwise_of_maps_to (fun _ hg => pack_mem hg) (fun G => f (pack G)),mul_sum]
  apply sum_congr rfl
  intro E he
  rw [← names he,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun _ hg => congrArg f (mem_filter.mp hg).2

theorem wire_sum (X : Batch r s d) (f : Family X.m → ℝ) :
    ∑ e ∈ keep X, f (pack (adj e)) =
      (↑(d.factorial^X.n * (r+s).factorial^X.m:ℕ):ℝ) *
        (X.n.factorial * ∑ E ∈ families X.n X.m d (r+s), f E) := by
  have hh : keep X = (simples X).filter (fun e => Function.Injective (row (adj e))) := by
    ext e
    simp [keep,retained,simples]
  rw [← matrix_sum,hh,matrix,sum_filter,sum_filter]
  exact simple_count X (fun G => if Function.Injective (row G) then f (pack G) else 0)

theorem forget (X : Batch r s d) (f : Family X.m → ℝ) :
    av (keep X) (fun e => f (pack (adj e))) = av (families X.n X.m d (r+s)) f := by
  have hh := wire_sum X (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at hh
  have hp : (↑(d.factorial^X.n * (r+s).factorial^X.m:ℕ):ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.mul_pos (Nat.pow_pos (Nat.factorial_pos _))
      (Nat.pow_pos (Nat.factorial_pos _)))
  have ha : (X.n.factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  rw [av,wire_sum,hh,av,mul_div_mul_left _ _ hp,mul_div_mul_left _ _ ha]

theorem factors_eq (X : Batch r s d) {e : Wire X} (he : e ∈ keep X) :
    factors r (pack (adj e)) = Z X e := by
  obtain ⟨hs,hi⟩ := mem_retained.mp he
  exact (factor_count hi).symm.trans (graphZ_wire hs)

theorem counts_eq (X : Batch r s d) (f : ℝ → ℝ) :
    av (keep X) (fun e => f (Z X e)) = av (families X.n X.m d (r+s)) (fun E => f (factors r E)) := by
  rw [← forget X]
  exact av_congr fun _ he => congrArg f (factors_eq X he).symm

theorem average_eq (X : Batch r s d) :
    av (keep X) (Z X) = av (families X.n X.m d (r+s)) (factors r) := counts_eq X id

theorem events_eq (X : Batch r s d) (p : ℝ → Prop) :
    prob (keep X) (fun e => p (Z X e)) = prob (families X.n X.m d (r+s)) (fun E => p (factors r E)) :=
  counts_eq X (fun z => if p z then 1 else 0)

end
end Occupy.Dual
