module
public import Selection

@[expose] public section
namespace Selection.Extremes
open Real MeasureTheory Finset Filter Topology
noncomputable section

variable {k : ℕ} {a b θ t : ℝ} {μ ν : Trial Bool}


variable {X : Type} [TopologicalSpace X] {D : Fin k → Eval X}
  {S T : Finset (Fin k)} {f g : (Fin k → X) → ℝ}

def Reads (I : Finset (Fin k)) (v : (Fin k → X) → ℝ) :=
  ∀ x y, (∀ i ∈ I, x i = y i) → v x = v y

omit [TopologicalSpace X] in
theorem Reads.sub {J : Finset (Fin k)} (hf : Reads S f) (h : S ⊆ J) : Reads J f :=
  fun x y e => hf x y (fun i hi => e i (h hi))

omit [TopologicalSpace X] in
theorem Reads.tail {u : (Fin (k+1) → X) → ℝ} {I : Finset (Fin (k+1))}
    (h : Reads I u) (x : X) :
    Reads (univ.filter fun i : Fin k => i.succ ∈ I) (fun w => u (Fin.cons x w)) := by
  intro v w e
  apply h
  intro i
  refine Fin.cases (by simp) (fun j hj => ?_) i
  simpa only [Fin.cons_succ] using e j (mem_filter.mpr ⟨mem_univ _,hj⟩)

omit [TopologicalSpace X] in
theorem Reads.omit_zero {u : (Fin (k+1) → X) → ℝ} {I : Finset (Fin (k+1))}
    (h : Reads I u) (hi : 0 ∉ I) (x y : X) (v : Fin k → X) :
    u (Fin.cons x v) = u (Fin.cons y v) := by
  apply h
  intro i
  exact Fin.cases (fun e => (hi e).elim) (fun j _ => by simp) i

theorem separated (h : ∀ i, Mean (D i)) (hd : Disjoint S T)
    (hf : Continuous f) (hg : Continuous g) (hs : Reads S f) (ht : Reads T g) :
    tensor D (fun u => f u * g u) = tensor D f * tensor D g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let E := tensor (Fin.tail D)
    have hm : Mean E := tensor_mean (fun i => h i.succ)
    let L := fun (q : (Fin (k+1) → X) → ℝ) (x : X) => E fun w => q (Fin.cons x w)
    have ct {q : (Fin (k+1) → X) → ℝ} (hq : Continuous q) : Continuous (L q) :=
      hm.vary (f := fun x w => q (Fin.cons x w)) (hq.comp (consWord_ct _))
    have tl {q : (Fin (k+1) → X) → ℝ} (hq : Continuous q) (x : X) :
        Continuous fun w => q (Fin.cons x w) :=
      hq.comp ((consWord_ct k).comp (continuous_const.prodMk continuous_id))
    have hh : tensor D (fun u => f u * g u) = D 0 (fun x => L f x * L g x) := by
      rw [tensor]
      apply congrArg (D 0)
      funext x
      exact ih (D := Fin.tail D) (fun i => h i.succ)
        (disjoint_left.mpr fun _ e a => disjoint_left.mp hd (mem_filter.mp e).2
          (mem_filter.mp a).2) (tl hf x) (tl hg x) (hs.tail x) (ht.tail x)
    rw [hh]
    change _ = D 0 (L f) * D 0 (L g)
    have fixed {q : (Fin (k+1) → X) → ℝ} {I} (hq : Reads I q) (h0 : 0 ∉ I) :
        L q = fun _ => D 0 (L q) := by
      funext x
      have hh : L q = fun _ => L q x := by
        funext y
        exact congrArg E (funext fun w => hq.omit_zero h0 y x w)
      exact (congrArg (D 0) hh |>.trans ((h 0).const _)).symm
    by_cases h0 : 0 ∈ S
    · have eq := fixed ht (disjoint_left.mp hd h0)
      calc
        _ = D 0 (fun x => L f x * D 0 (L g)) := congrArg (D 0) (funext fun x =>
          congrArg (L f x * ·) (congrFun eq x))
        _ = _ := (h 0).right _ (ct hf)
    · have eq := fixed hs h0
      calc
        _ = D 0 (fun x => D 0 (L f) * L g x) := congrArg (D 0) (funext fun x =>
          congrArg (· * L g x) (congrFun eq x))
        _ = _ := (h 0).left _ (ct hg)

end
end Selection.Extremes
