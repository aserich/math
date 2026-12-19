module
public import OddSpin.FreshReads

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # The operation of differentiating a marked observable -/

abbrev Observable := ℕ → Team → Shape → ℝ

def Known (ms : List ℝ) (F : Observable) :=
  ∀ n A, smallSet n A → Reads n ms (F n A)

def step (F : Observable) : Observable := fun n A T =>
  (∑ i ∈ Finset.range n \ A, F n (insert i A) T) -
    fresh n T (F (n+1) (insert n A))

variable {n i : ℕ} {A : Team} {ms : List ℝ} {T : Shape} {F G : Observable}

lemma oldSmall (hs : smallSet n A) (hi : i ∈ Finset.range n \ A) :
    smallSet n (insert i A) := by
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl|hj
  · exact Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1
  · exact hs _ hj

lemma Known.step (hf : Known ms F) : Known ms (Layer.step F) := by
  intro n A hs
  exact (Reads.sum (p:=fun i => F n (insert i A)) (fun i hi => hf _ _ (oldSmall hs hi))).sub
    (hf _ _ (insert_small hs)).fresh

lemma Known.scale (hf : Known ms F) (b : ℝ) : Known ms (fun n A T => b * F n A T) :=
  fun _ _ hs => (hf _ _ hs).scale b

lemma Known.sum {ι : Type} {f : ι → Observable} {s : Finset ι}
    (hf : ∀ i ∈ s, Known ms (f i)) :
    Known ms (fun n A T => ∑ i ∈ s, f i n A T) :=
  fun _ _ hs => Reads.sum (fun i hi => hf i hi _ _ hs)

lemma Known.sub (hf : Known ms F) (hg : Known ms G) :
    Known ms (fun n A T => F n A T-G n A T) :=
  fun _ _ hs => (hf _ _ hs).sub (hg _ _ hs)

lemma step_scale (b : ℝ) (F : Observable) (n : ℕ) (A : Team) (T : Shape) :
    step (fun n A T => b * F n A T) n A T = b * step F n A T := by
  simp [step,fresh_scale,Finset.mul_sum,mul_sub]

lemma step_sum {ι : Type} {p : ι → Observable} {s : Finset ι}
    (hp : ∀ i ∈ s, Known ms (p i)) (hs : smallSet n A) (T : Shape) :
    step (fun n A T => ∑ i ∈ s, p i n A T) n A T = ∑ i ∈ s, step (p i) n A T := by
  simp only [step,Finset.sum_sub_distrib]
  rw [fr_sum T (p:=fun i => p i (n+1) (insert n A))
    (fun i hi => hp i hi _ _ (insert_small hs)),Finset.sum_comm]

lemma step_sub (hf : Known ms F) (hg : Known ms G) (hs : smallSet n A) (T : Shape) :
    step (fun n A T => F n A T-G n A T) n A T = step F n A T-step G n A T := by
  simp only [step,Finset.sum_sub_distrib]
  rw [fr_sub T (hf _ _ (insert_small hs)) (hg _ _ (insert_small hs))]
  ring

def coef (F : Observable) : ℕ → Observable
  | 0 => F
  | j+1 => fun n A T => ((j:ℝ)+1)⁻¹ * step (coef F j) n A T

lemma Known.coef (hf : Known ms F) : ∀ j, Known ms (Layer.coef F j)
  | 0 => hf
  | j+1 => (hf.coef j).step.scale _

def partialSum (F : Observable) (j : ℕ) (t : ℝ) : Observable :=
  fun n A T => ∑ i ∈ Finset.range j, t^i * coef F i n A T

lemma Known.partialSum (hf : Known ms F) (j : ℕ) (t : ℝ) :
    Known ms (Layer.partialSum F j t) :=
  Known.sum (f:=fun i n A T => t^i * Layer.coef F i n A T) (fun i _ => (hf.coef i).scale _)

lemma partialD (hf : Known ms F) (j : ℕ) (t : ℝ) (hs : smallSet n A) (T : Shape) :
    HasDerivAt (fun s => partialSum F (j+1) s n A T)
      (step (partialSum F j t) n A T) t := by
  unfold partialSum
  simp only [Finset.sum_range_succ' (n:=j),pow_zero,one_mul]
  rw [step_sum (p:=fun i n A T => t^i * coef F i n A T)
    (fun i _ => (hf.coef i).scale _) hs T]
  refine HasDerivAt.add_const _ (HasDerivAt.fun_sum fun i _ => ?_)
  rw [step_scale]
  convert ((hasDerivAt_pow (i+1) t).mul_const (coef F (i+1) n A T)) using 1
  simp [coef]; field_simp


end
end OddSpin.Layer
