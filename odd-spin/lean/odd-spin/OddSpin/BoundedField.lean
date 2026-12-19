module
public import OddSpin.UniformStar

@[expose] public section
open MeasureTheory Filter Topology
open OAI.DilutedSpinGlass OAI.DilutedSpinGlass.UniversalDictionary.Flexible
open scoped NNReal
namespace OddSpin.Link
noncomputable section
open OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement
open HeterogeneousMarks PhysicalRoot KernelTower PrescribedTree ConcreteReservoir
attribute [local instance] carrierMeasurable carrierBorel
open Layer OddSpin.Tree Kernel
open OAI.DilutedSpinGlass.UniversalDictionary


/-! # Approximating a moment hierarchy by finite, real cavity fields

Scaling the leaf magnetizations by t ∈ (-1,1) removes the two infinite
fields. A test of degree j loses precisely the factor t^j, independently
of the number of levels and the shape of the tree. -/

variable {X : Type} {L k n : ℕ} {A : Team} {T : Shape} {t : ℝ}

def weights (P : Law X) : FiniteLaw (Fin P.n) := ⟨P.w,fun i => (P.pos i).le,P.total⟩

lemma weights_avg (P : Law X) (f : X → ℝ) : (weights P).expect (fun i => f (P.val i)) =
    P.avg f := rfl

def interior (t : ℝ) : {l : ℕ} → (m : Fin l → ℝ) → Layer.Trial (levels m) → Hierarchy l
  | 0,_,x => Real.artanh (t*pol x)
  | l+1,m,x =>
    let P := kids (ms:=levels (fun i : Fin l => m i.succ) ++ [1]) x
    (weights P).asProbability fun i => interior t (fun j => m j.succ) (P.val i)

lemma interior_finite (m : Fin L → ℝ) (x : Layer.Trial (levels m)) :
    FiniteHierarchy L (interior t m x) := by
  induction L with
  | zero => trivial
  | succ l ih =>
    let P := kids (ms:=levels (fun i : Fin l => m i.succ) ++ [1]) x
    exact Cavity.finite_measure (weights P) (fun i => interior t (fun j => m j.succ) (P.val i))
      (fun i => ih _ _)

lemma interior_read (ht : |t|<1) (m : Fin L → ℝ) (hm : ∀ i, m i ≤ 1) (x : Layer.Trial (levels m))
    (h : Good n T) (hs : smallSet n A) :
    Layer.test (fieldMark m (interior t m x)) T A (fun _ => OneStep.sign) =
      t^A.card * Layer.test x T A (fun _ => OneStep.sign) := by
  induction L generalizing A with
  | zero =>
    have hv : |t * pol x| < 1 := by rw [abs_mul]; nlinarith [pol_abs x,abs_nonneg t]
    change Layer.test (polarized (Real.tanh (Real.artanh (t*pol x)))) T A _ =
      _ * Layer.test (ms:=[1]) x T A _
    erw [Real.tanh_artanh (abs_lt.mp hv),thermal_test _ h hs,thermal_test _ h hs,
      polarized_pol hv.le,mul_pow]
  | succ l ih =>
    let m' : Fin l → ℝ := fun i => m i.succ
    let P := kids (ms:=levels m' ++ [1]) x
    let f := fun i => interior t m' (P.val i)
    have hc := covers h.1 (hm 0) hs
    have hb : ∏ B ∈ parts T (m 0) A, t^B.card = t^A.card := by
      simpa only [Finset.prod_const] using hc.prod (fun _ => t)
    change Layer.test (fieldMark m ((weights P).asProbability f)) T A _ = _
    rw [fieldMark_pm,←hb]
    change (∏ B ∈ parts T (m 0) A, (lawOf (weights P) (fun i => fieldMark m' (f i))).avg
      (fun z => Layer.test z T B (fun _ => OneStep.sign))) = _ *
      ∏ B ∈ parts T (m 0) A, P.avg (fun z => Layer.test z T B (fun _ => OneStep.sign))
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun B hB => ?_
    rw [lawOf_avg,← Law.scale]
    refine (weights P).expect_congr fun i => ?_
    exact ih m' (fun i => hm i.succ) _ (hs.sub (hc.sub B hB))

abbrev outer (t : ℝ) (L : ℕ) (x : Mark (grid L)) : Stationary.Trial L where
  α := Fin (kids (ms:=grid L ++ [1]) x).n
  law := weights (kids (ms:=grid L ++ [1]) x)
  mark i := interior t (gridM L) ((kids (ms:=grid L ++ [1]) x).val i)
  small _ := interior_finite _ _

lemma grid_top (L : ℕ) (i : Fin L) : gridM L i ≤ 1 :=
  (gridExponents_mono L (Fin.le_last i.castSucc)).trans_eq (gridExponents_last L)

lemma outer_read (ht : |t|<1) (L : ℕ) (x : Mark (grid L)) (hn : 0<n) (h : Good n T) :
    (row (outer t L x)).read n T = t^n * moment x OneStep.sign n T := by
  rw [Record.read]
  change moment (roots _) _ _ _ = _
  rw [root_read _ hn h,moment_zero _ hn h.1,←Law.scale]
  let P := kids (ms:=grid L ++ [1]) x
  refine (weights P).expect_congr fun i => ?_
  simpa only [Finset.card_range,moment,P] using interior_read ht _ (grid_top L) (P.val i) h
    (A:=Finset.range n) (fun _ hi => Finset.mem_range.mp hi)



lemma all_plus (ms : List ℝ) (A : Team) (T : Shape) :
    Layer.test (Layer.fixed false ms) T A (fun _ => OneStep.sign) = 1 := by
  induction ms generalizing A with
  | nil => simp [Layer.fixed,Layer.test, OneStep.sign]
  | cons m ms ih =>
    rw [Layer.fixed,Layer.test]
    simp only [kids_node,Law.point_avg,ih,Finset.prod_const_one]

def flank (k L : ℕ) (x : Layer.Trial (grid L)) (i : Fin (k+1)) : Layer.Trial (grid L) :=
  if i=0 then x else Layer.fixed false _

def probe (t : ℝ) (k L : ℕ) (x : Mark (grid L)) : Menu L (k+1) :=
  let P := kids (ms:=grid L++[1]) x
  Cavity.menu (weights P) (fun u => (0,⟨fun i => interior t (gridM L) (flank k L (P.val u) i),
    fun _ => interior_finite _ _⟩))

lemma probe_read (ht : |t|<1) (k L : ℕ) (x : Mark (grid L)) (hn : 0<n) (h : Good n T) :
    (path (probe t k L x)).read n T = (t^n)^(k+1) * moment x OneStep.sign n T := by
  let P := kids (ms:=grid L++[1]) x
  change moment (route _) _ _ _ = _
  rw [menu_read _ hn h,probe,Cavity.menu_mean (g:=fun v => ∏ i,
    moment (fieldMark (gridM L) (v.2.val i)) OneStep.sign n T),moment_zero _ hn h.1,←Law.scale]
  refine (weights P).expect_congr fun u => ?_
  have hi (y : Layer.Trial (grid L)) :
      moment (fieldMark (gridM L) (interior t (gridM L) y)) OneStep.sign n T =
        t^n * moment y OneStep.sign n T := by
    simpa only [Finset.card_range,moment] using interior_read ht _ (grid_top L) y h
      (A:=Finset.range n) (fun _ hi => Finset.mem_range.mp hi)
  simp only [hi,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [Fin.prod_univ_succ]
  simp [flank,moment,all_plus]

end
end OddSpin.Link
