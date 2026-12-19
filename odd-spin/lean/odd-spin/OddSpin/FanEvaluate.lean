module
public import OddSpin.FanCollision

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Empirical nested laws and their joint tests -/
open OneStep
variable {N n : ℕ} [NeZero N] {u m : ℝ} {ms : List ℝ} {T : Shape} {S A B : Team}

/-- The empirical law of a deterministic colouring of the fan. -/
def empiricalFan {N : ℕ} [NeZero N] :
    (ms : List ℝ) → (Address N ms → Bool) → Spin ms
  | [], f => leaf (f ())
  | m::ms, f => node m ((childLaw N).map
      fun i => empiricalFan ms (fun x => f (addr m i x)))

def fanWord (f : Address N ms → Bool) (S : Team) (v : Assignment N ms) :=
  ∏ i ∈ S, sign (f (v i))

omit [NeZero N] in
lemma graft_word (f : Address N (m::ms) → Bool) (hd : Disjoint A B)
    (v : Assignment N (m::ms)) (j : Fin N) (w : Assignment N ms) :
    fanWord f (A∪B) (graft A v j w) =
      fanWord f B v * fanWord (fun x => f (addr m j x)) A w := by
  rw [fanWord,Finset.prod_union hd,mul_comm]
  congr 1
  · exact Finset.prod_congr rfl fun i hi => by
      rw [graft,ite_eq_right (show i∉A from fun h => Finset.disjoint_left.mp hd h hi)]
  exact Finset.prod_congr rfl fun i hi => by rw [graft,ite_eq_left hi]

lemma assemble_word (f : Address N (m::ms) → Bool) (hd : Disjoint A B)
    (P : Law (Assignment N (m::ms))) (Q : Law (Assignment N ms)) :
    (assemble A P Q).avg (fanWord f (A∪B)) =
      (childLaw N).avg (fun j => Q.avg (fanWord (fun x => f (addr m j x)) A)) *
      P.avg (fanWord f B) := by
  simp only [assemble,Law.raw_avg,graft_word f hd,Law.scale]
  rw [← Law.scale]
  exact Law.congr P fun _ => mul_comm _ _

def FanModel (N : ℕ) [NeZero N] (ms : List ℝ) (u : ℝ) (T : Shape) (S : Team) :=
  ∃ P : Law (Assignment N ms),
    (∀ f, P.avg (fanWord f S) = test (empiricalFan ms f) T S (fun _ => sign)) ∧
    P.avg (fun v => yes (¬Matches u T S v)) ≤ ms.length * (S.card:ℝ)^2 / N

lemma fan_cost (h : A.Nonempty) (hd : Disjoint A B) (d : ℕ) (N : ℕ) :
    (d+1:ℝ)*(B.card:ℝ)^2/N + (B.card:ℝ)/N + d*(A.card:ℝ)^2/N ≤
      (d+1:ℝ)*((A∪B).card:ℝ)^2/N := by
  rw [← add_div,← add_div,Finset.card_union_of_disjoint hd,Nat.cast_add]
  have h₁ : 1 ≤ (A.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr h
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (Nat.cast_nonneg (α:=ℝ) B.card),
    show (0:ℝ) ≤ d * A.card * B.card by positivity]


end
end OddSpin.Layer
