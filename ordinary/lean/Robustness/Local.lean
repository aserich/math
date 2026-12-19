module
public import Robustness.Difference
public import Robustness.Extreme

@[expose] public section
namespace RowLP.Stability
open MultiView.Many MultiView.Gaussian MultiView.Information
open Finset hiding diag
open Matrix Real Filter Topology ProbabilityTheory MeasureTheory
noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]


/-! Local functions of disjoint object sets are independent.
Here we use the actual Gaussian source, with one coordinate block per row. -/

variable {J : Type*} [Fintype J] [DecidableEq J]
    {S T : Finset J} {f g : EuclideanSpace ℝ J → ℝ}

def Reads (S : Finset J) (f : EuclideanSpace ℝ J → ℝ) : Prop :=
  ∀ x y : EuclideanSpace ℝ J, (∀ j ∈ S, x.ofLp j = y.ofLp j) → f x = f y

def pad (S : Finset J) (x : S → ℝ) : EuclideanSpace ℝ J :=
  WithLp.toLp 2 (fun i => if h : i ∈ S then x ⟨i,h⟩ else 0)

def extract (S : Finset J) (x : J → ℝ) : S → ℝ := fun i => x i.val

theorem pad_measurable (S : Finset J) : Measurable (pad S) := by
  apply (PiLp.continuous_toLp 2 (fun _ : J => ℝ)).measurable.comp
  apply Measurable.of_eval
  intro i
  by_cases e : i ∈ S
  · simp only [dite_eq_left e]
    exact measurable_pi_apply _
  · simp only [dite_eq_right e]
    exact measurable_const

omit [Fintype J] in
theorem Reads.factor (hf : Reads S f) :
    f ∘ (WithLp.toLp 2) = (f ∘ pad S) ∘ extract S := by
  funext x
  apply hf
  intro i hi
  simp [pad,extract,hi]

theorem Reads.independent (hs : Disjoint S T) (hS : Reads S f) (hT : Reads T g)
    (hf : Measurable f) (hg : Measurable g) :
    IndepFun f g (stdGaussian (EuclideanSpace ℝ J)) := by
  let μ : Measure (J → ℝ) := Measure.pi (fun _ => gaussianReal 0 1)
  have he : iIndepFun (fun (i : J) (x : J → ℝ) => x i) μ :=
    iIndepFun_pi (μ:=fun _ : J => gaussianReal 0 1) (X:=fun _ : J => id)
      fun _ => measurable_id.aemeasurable
  have hd : IndepFun (extract S) (extract T) μ :=
    he.indepFun_finset S T hs (fun i => measurable_pi_apply i)
  have hi : IndepFun (f ∘ WithLp.toLp 2) (g ∘ WithLp.toLp 2) μ := by
    rw [hS.factor,hT.factor]
    exact hd.comp (hf.comp (pad_measurable S)) (hg.comp (pad_measurable T))
  have hm := (PiLp.continuous_toLp 2 (fun _ : J => ℝ)).measurable
  rw [← map_pi_eq_stdGaussian,indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable,
    Measure.map_map (hf.prodMk hg) hm,Measure.map_map hf hm,Measure.map_map hg hm]
  exact (indepFun_iff_map_prod_eq_prod_map_map (hf.comp hm).aemeasurable
    (hg.comp hm).aemeasurable).mp hi


variable {I D : Type*} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

theorem reads_pair (C : Joint V D) (R : Edge V → Matrix D D ℝ)
    (B : Finset V) (i j : I) (b : ℝ) :
    Reads (({i,j} : Finset I) ×ˢ univ)
      (sample (Raw.generation I C) R (swapCoeff B i j) b) := by
  intro x y he
  have drawn (v : Row V I) (hv : v.2 ∈ ({i,j} : Finset I)) :
      MultiView.Many.row (Raw.generation I C *ᵥ x.ofLp) v = MultiView.Many.row (Raw.generation I C *ᵥ y.ofLp) v := by
    funext d
    unfold MultiView.Many.row Matrix.mulVec dotProduct
    apply sum_congr rfl
    intro w _
    by_cases hw : v.2 = w.1
    · rw [he w (mem_product.mpr ⟨hw ▸ hv,mem_univ _⟩)]
    · simp [Raw.generation,hw]
  unfold sample statistic
  congr 1
  apply sum_congr rfl
  intro p _
  by_cases hp : p ∈ itemsIn V ({i,j} : Finset I)
  · have hs := (mem_product.mp (mem_product.mp hp).2)
    unfold observed pairValue
    rw [drawn (left p) hs.1,drawn (right p) hs.2]
  · rw [coeff_zero B (i:=i) (j:=j) (by simp) (by simp) p hp,zero_mul,zero_mul]

theorem separate_pairs {C : Joint V D} {R : Edge V → Matrix D D ℝ}
    (H : Cross (Raw.generation I C) R) (B : Finset V) (b : ℝ)
    {i j k l : I} (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) :
    IndepFun (sample (Raw.generation I C) R (swapCoeff B i j) b)
      (sample (Raw.generation I C) R (swapCoeff B k l) b)
      (stdGaussian (EuclideanSpace ℝ (Input V I D))) := by
  refine Reads.independent ?_ (reads_pair C R B i j b) (reads_pair C R B k l b)
    (sample_measurable H _ _) (sample_measurable H _ _)
  rw [disjoint_left]
  intro p hp hq
  have hi := (mem_product.mp hp).1
  have hk := (mem_product.mp hq).1
  simp only [mem_insert,mem_singleton] at hi hk
  rcases hi with e|e <;> rcases hk with f|f <;> first
    | exact ik (e.symm.trans f)
    | exact il (e.symm.trans f)
    | exact jk (e.symm.trans f)
    | exact jl (e.symm.trans f)

end
end RowLP.Stability

