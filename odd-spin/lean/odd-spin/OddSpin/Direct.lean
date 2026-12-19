module

public import OddSpin.Hierarchy

@[expose] public section

open Filter Topology
namespace OddSpin.Kernel

noncomputable section

/-!
Positivity of the reflected joining gap at every depth, followed by
concavity of the Poisson star. This proof assumes no insertion series.
-/

theorem power_inside {x q : ℝ} (hx : |x| < 1) (hq : 0 < q) (hq' : q ≤ 1) :
    |1-(1-x)^q| < 1 := by
  obtain ⟨hl,hu⟩ := abs_lt.mp hx
  have hp : 0 < 1-x := by linarith
  have hr : (1-x)^q < (2:ℝ)^q := Real.rpow_lt_rpow hp.le (by linarith) hq
  have hs : (2:ℝ)^q ≤ (2:ℝ)^((1:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hq'
  rw [Real.rpow_one] at hs
  rw [abs_lt]
  constructor <;> linarith [Real.rpow_pos_of_pos hp q]

theorem represent {ms : List ℝ} (ho : ordered ms) {q : ℝ} (hq : 0 < q) (hq' : q ≤ top ms) :
    Represented (kernel ms q) ∧ ∀ x y, |kernel ms q x y| < 1 := by
  induction ms generalizing q with
  | nil =>
    have hb (x y : Weight) : |spinMean x * spinMean y| < 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (spin_interior y).le).trans_lt
        (spin_interior x)
    refine ⟨((Represented.simple spinMean).fractional hb hq hq').congr ?_,?_⟩
    · exact fun x y => (nil_kernel q x y).symm
    · intro x y
      rw [nil_kernel]
      exact power_inside (hb x y) hq hq'
  | cons m ms ih =>
    obtain ⟨hm,hmt,ht⟩ := ho
    obtain ⟨hr,hb⟩ := ih ht hm hmt
    have h₀ := div_pos hq hm
    have h₁ : q/m ≤ 1 := (div_le_one hm).mpr hq'
    have hsub : Represented (subkernel ms m) := hr.avg (tilted ms m)
    have hsb (μ ν : Law (Hier ms)) : |subkernel ms m μ ν| < 1 :=
       (tilted ms m μ).inside (fun x => (tilted ms m ν).inside (hb x))
    refine ⟨(hsub.fractional hsb h₀ h₁).congr ?_,?_⟩
    · exact fun x y => (node_kernel hm ms x y q).symm
    · intro x y
      rw [node_kernel hm]
      exact power_inside (hsb x y) h₀ h₁

theorem gap_gram {ms : List ℝ} (ho : ordered ms) : Represented (gap ms) := by
  have hp := top_pos ho
  obtain ⟨hr,hb⟩ := represent ho hp le_rfl
  refine ((hr.log hb).scale (inv_pos.mpr hp).le).congr ?_
  intro x y
  rw [kernel, sub_sub_cancel, Real.log_exp]
  field_simp

open Join
/-- Each count pair n specifies a finite law of quenched roots.
    The value at n+m is obtained by taking two independent roots and
    joining their weights with all signs of the second list reversed.
    In a sign-symmetric star this reversal preserves the law. -/
structure Lists (ms : List ℝ) (F : Counts → ℝ) (μ : Counts → Law (Hier ms)) (C : ℝ) : Prop where
  growth : ∀ n, |F n| ≤ C * size n
  one : ∀ n, (μ n).avg (val ms) = F n
  two : ∀ n m, (μ n).avg (fun x => (μ m).avg (fun y => val ms (join ms x y))) = F (n+m)

variable {ms : List ℝ} {μ : Counts → Law (Hier ms)} {F : Counts → ℝ} {C B : ℝ}

theorem Lists.realize (h : Lists ms F μ C) (ho : ordered ms) :
    ∃ (I : Type) (R : Counts → lp (fun _ : I => ℝ) 2), Joining F R C := by
  obtain ⟨I,φ,hφ⟩ := (gap_gram ho).avg μ
  have hh (n m : Counts) : HasSum (fun i => (1:ℝ) * φ n i * φ m i)
      (F n+F m-F (n+m)) := by
    have he := hφ n m
    simp only [gap,Law.sub,Law.add,Law.const,h.one,h.two] at he
    simpa only [one_mul] using he
  obtain ⟨R,hR,_⟩ := build_gram h.growth (fun _ : I => (zero_le_one : (0:ℝ) ≤ 1)) hh
  exact ⟨I,R,hR⟩

theorem Lists.concave (h : Lists ms F μ C) (ho : ordered ms) (d : NNReal) :
    ConcaveOn ℝ (Set.Icc (0:ℝ) 1) (site F d) := by
  obtain ⟨_,_,hj⟩ := h.realize ho
  exact hj.concave d

theorem Lists.strict (h : Lists ms F μ C) (ho : ordered ms) {d : NNReal}
    (hd : 0 < (d:ℝ)) (hb : ∀ n, |diff F n| ≤ B)
    (hs : diff F right < diff F left) :
    StrictConcaveOn ℝ (Set.Icc (0:ℝ) 1) (site F d) := by
  obtain ⟨_,R,hj⟩ := h.realize ho
  apply hj.strict hb _ hd
  intro he
  have hpos := sub_pos.mpr hs
  rw [hj.diff_gap, he,sub_self,norm_zero] at hpos
  norm_num at hpos

end
end OddSpin.Kernel
