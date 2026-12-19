module
public import OddSpin.LeafBranch

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Additive operations under the attachment kernel -/

variable {X ι : Type} {ms : List ℝ} {n : ℕ} {f g : Shape → ℝ}

lemma Reads.scale (h : Reads n ms f) (a : ℝ) : Reads n ms (fun T => a * f T) :=
  fun _ _ he => congrArg (a * ·) (h _ _ he)

lemma Reads.sub (h : Reads n ms f) (h' : Reads n ms g) : Reads n ms (fun T => f T - g T) :=
  fun _ _ he => congrArg₂ (· - ·) (h _ _ he) (h' _ _ he)

lemma Reads.sum {p : ι → Shape → ℝ} {s : Finset ι}
    (h : ∀ i ∈ s, Reads n ms (p i)) : Reads n ms (fun T => ∑ i ∈ s, p i T) :=
  fun _ _ he => Finset.sum_congr rfl fun i hi => h i hi _ _ he

lemma Reads.avg {P : Law X} {p : X → Shape → ℝ}
    (h : ∀ i, Reads n ms (p i)) : Reads n ms (fun T => P.avg (fun i => p i T)) :=
  fun _ _ he => P.congr fun _ => h _ _ _ he

lemma reads_joins {u : ℝ} {A : Team} (ha : smallSet n A) (hu : u ∈ ms) :
    Reads (n+1) ms (fun T => yes (joins n T u A)) := by
  intro T U he
  exact congrArg yes (propext (exists_congr fun i => and_congr_right fun hi =>
    he u hu n (Nat.lt_succ_self n) i (Nat.lt_succ_of_lt (ha i hi))))

lemma fr_add (T : Shape) (h : Reads (n+1) ms f) (h' : Reads (n+1) ms g) :
    fresh n T (fun U => f U + g U) = fresh n T f + fresh n T g := by
  obtain ⟨_,a⟩ := h.bound
  obtain ⟨_,b⟩ := h'.bound
  exact fresh_add _ _ h.meas h'.meas a b

lemma fr_sub (T : Shape) (h : Reads (n+1) ms f) (h' : Reads (n+1) ms g) :
    fresh n T (fun U => f U - g U) = fresh n T f - fresh n T g := by
  have hh := fr_add T h (h'.scale (-1))
  rw [fresh_scale] at hh
  simpa [sub_eq_add_neg] using hh

lemma fr_sum (T : Shape) {p : ι → Shape → ℝ} {s : Finset ι}
    (h : ∀ i ∈ s, Reads (n+1) ms (p i)) :
    fresh n T (fun U => ∑ i ∈ s, p i U) = ∑ i ∈ s, fresh n T (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fresh_const]
  | @insert i s hi ih =>
    have h₀ := h i (Finset.mem_insert_self i s)
    have h₁ := fun j (hj : j ∈ s) => h j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi,fr_add T h₀ (Reads.sum h₁),ih h₁]

lemma fr_avg (T : Shape) (P : Law X) {p : X → Shape → ℝ}
    (h : ∀ i, Reads (n+1) ms (p i)) :
    fresh n T (fun U => P.avg (fun i => p i U)) = P.avg (fun i => fresh n T (p i)) := by
  unfold Law.avg
  rw [fr_sum T (p:=fun i U => P.w i * p (P.val i) U) (fun i _ => (h _).scale _)]
  simp only [fresh_scale]

lemma avg_sum (P : Law X) (s : Finset ι) (p : ι → X → ℝ) :
    P.avg (fun x => ∑ i ∈ s, p i x) = ∑ i ∈ s, P.avg (p i) := by
  simp only [Law.avg,Finset.mul_sum]
  rw [Finset.sum_comm]


end
end OddSpin.Layer
