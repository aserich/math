module
public import Extremes.Independent

@[expose] public section
namespace Selection.Extremes
open Real MeasureTheory Finset Filter Topology
noncomputable section

variable {k : ℕ} {a b θ t : ℝ} {μ ν : Trial Bool}


variable {X : Type} [TopologicalSpace X] {D : Fin k → Eval X}
  {S T : Finset (Fin k)} {f g : (Fin k → X) → ℝ}

theorem many_ct {u : Fin k → X → ℝ} (hc : ∀ i, Continuous (u i)) (I : Finset (Fin k)) :
    Continuous fun w : Fin k → X => ∏ i ∈ I, u i (w i) :=
  continuous_finsetProd I (fun i _ => (hc i).comp (continuous_apply i))

omit [TopologicalSpace X] in
theorem many_reads (u : Fin k → X → ℝ) (I : Finset (Fin k)) :
    Reads I fun w => ∏ i ∈ I, u i (w i) :=
  fun _ _ h => prod_congr rfl fun i hi => congrArg (u i) (h i hi)

theorem one_eval (h : ∀ i, Mean (D i)) {u : X → ℝ} (hc : Continuous u) (j : Fin k) :
    tensor D (fun w => u (w j)) = D j u := by
  rw [← tensor_resample h (g := fun w => u (w j)) (hc.comp (continuous_apply _)) j]
  simp only [Function.update_self]
  exact (tensor_mean h).const _

theorem many_eval (h : ∀ i, Mean (D i)) {u : Fin k → X → ℝ}
    (hc : ∀ i, Continuous (u i)) (I : Finset (Fin k)) :
    tensor D (fun w => ∏ i ∈ I, u i (w i)) = ∏ i ∈ I, D i (u i) := by
  induction I using Finset.induction_on with
  | empty => simpa only [prod_empty] using (tensor_mean h).const 1
  | @insert j I hj ih =>
    have h1 : Reads {j} fun w => u j (w j) :=
      fun x y e => congrArg _ (e j (mem_singleton_self _))
    simp only [prod_insert hj]
    erw [separated h (disjoint_singleton_left.mpr hj) ((hc j).comp (continuous_apply j))
      (many_ct hc I) h1 (many_reads u I),one_eval h (hc j) j,ih]

omit [TopologicalSpace X] in
theorem Reads.mul (hs : Reads S f) (ht : Reads T g) :
    Reads (S ∪ T) (fun w => f w * g w) :=
  fun x y e => congrArg₂ (· * ·) (hs x y (fun i hi => e i (mem_union_left _ hi)))
    (ht x y (fun i hi => e i (mem_union_right _ hi)))

omit [TopologicalSpace X] in
theorem Reads.map (hs : Reads S f) (v : ℝ → ℝ) : Reads S fun w => v (f w) :=
  fun x y e => congrArg v (hs x y e)

theorem sep_phi (h : ∀ i, Mean (D i)) (hd : Disjoint S T)
    (hf : Continuous f) (hg : Continuous g) (hs : Reads S f) (ht : Reads T g)
    (ef : tensor D f = 1) (eg : tensor D g = 1) :
    tensor D (fun w => phi (f w * g w)) =
      tensor D (fun w => phi (f w)) + tensor D (fun w => phi (g w)) := by
  have id (a b : ℝ) : phi (a*b) =
      (phi a * b + a * phi b) + ((a*b - a) - b) + 1 := by
    unfold phi
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    rw [Real.log_mul ha hb]
    ring
  have a : Continuous (fun w => phi (f w)) := phi_ct.comp hf
  have b : Continuous (fun w => phi (g w)) := phi_ct.comp hg
  have m := tensor_mean h
  simp only [id]
  erw [m.add (((a.mul hg).add (hf.mul b)).add (((hf.mul hg).sub hf).sub hg)) continuous_const,
    m.add ((a.mul hg).add (hf.mul b)) (((hf.mul hg).sub hf).sub hg),
    m.add (a.mul hg) (hf.mul b),m.sub ((hf.mul hg).sub hf) hg,m.sub (hf.mul hg) hf,
    m.const 1,separated h hd a hg (hs.map phi) ht,separated h hd hf b hs (ht.map phi),
    separated h hd hf hg hs ht,ef,eg]
  ring

end
end Selection.Extremes
