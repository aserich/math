module
public import OddSpin.Tape

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Finite conditional experiments on a list of exponents
The exponent 0 is the quenched expectation and the exponent 1
integrates a thermal spin. There is no assumption of binary branching. -/

def Tower (X : Type) : List ℝ → Type
  | [] => X
  | _::ms => Law (Tower X ms)

variable {X Y Z : Type} {ms : List ℝ} {m : ℝ}

def node (m : ℝ) (P : Law (Tower X ms)) : Tower X (m::ms) := P
def kids (P : Tower X (m::ms)) : Law (Tower X ms) := P

@[simp] lemma kids_node (m : ℝ) (P : Law (Tower X ms)) : kids (node m P) = P := rfl

def leaf (x : X) : Tower X [] := x
def atom (x : Tower X []) : X := x
@[simp] lemma atom_leaf (x : X) : atom (leaf x) = x := rfl

def link (f : X → Y → Z) : {ms : List ℝ} → Tower X ms → Tower Y ms → Tower Z ms
  | [],x,y => leaf (f (atom x) (atom y))
  | m::_,x,y => node m ((kids x).raw (kids y) (link f))

def replace (f : X → Y) : {ms : List ℝ} → Tower X ms → Tower Y ms
  | [],x => leaf (f (atom x))
  | m::_,x => node m ((kids x).map (replace f))

def fixed (x : X) : (ms : List ℝ) → Tower X ms
  | [] => leaf x
  | m::ms => node m (Law.point (fixed x ms))

def mean : {ms : List ℝ} → Tower X ms → (X → ℝ) → ℝ
  | [],x,f => f (atom x)
  | _::_,x,f => (kids x).avg fun a => mean a f

lemma mean_fixed (x : X) (ms : List ℝ) (f : X → ℝ) : mean (fixed x ms) f = f x := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp [fixed,mean,ih]

def test : {ms : List ℝ} → Tower X ms → Shape → Team → (ℕ → X → ℝ) → ℝ
  | [],x,_,S,f => ∏ i ∈ S, f i (atom x)
  | m::_,x,T,S,f =>
    ∏ A ∈ parts T m S, (kids x).avg fun y => test y T A f

@[simp] lemma test_empty (x : Tower X ms) (T : Shape) (f : ℕ → X → ℝ) :
    test x T ∅ f = 1 := by
  cases ms <;> simp [test,parts]

lemma test_congr {T U : Shape} {S : Team} {f g : ℕ → X → ℝ}
    (x : Tower X ms) (h : ∀ m ∈ ms, ∀ i ∈ S, ∀ j ∈ S, (m ≤ T i j ↔ m ≤ U i j))
    (he : ∀ i ∈ S, ∀ a, f i a = g i a) : test x T S f = test x U S g := by
  induction ms generalizing S with
  | nil => exact Finset.prod_congr rfl (fun i hi => he i hi (atom x))
  | cons m ms ih =>
    rw [test,test,cell_level (h m List.mem_cons_self)]
    apply Finset.prod_congr rfl
    intro A ha
    apply Law.congr
    intro j
    exact ih _ (fun u hu i hi l hl => h u (List.mem_cons_of_mem _ hu)
      i (part_sub ha hi) l (part_sub ha hl)) (fun i hi => he i (part_sub ha hi))

lemma test_reads (x : Tower X ms) (f : ℕ → X → ℝ) {n : ℕ} {S : Team} (hs : smallSet n S) :
    Reads n ms (fun T => test x T S f) :=
  fun _ _ h => test_congr x (fun u hu i hi j hj => h u hu i (hs i hi) j (hs j hj))
    (fun _ _ _ => rfl)

lemma test_replace (x : Tower X ms) (u : X → Y) (T : Shape) (S : Team) (f : ℕ → Y → ℝ) :
    test (replace u x) T S f = test x T S (fun i a => f i (u a)) := by
  induction ms generalizing S with
  | nil => rfl
  | cons m ms ih =>
    rw [test,test,replace,kids_node]
    exact Finset.prod_congr rfl (fun A _ => by simp only [Law.map_avg,ih])

lemma test_link (x : Tower X ms) (y : Tower Y ms) (u : X → Y → Z) (T : Shape) (S : Team)
    (f : ℕ → X → ℝ) (g : ℕ → Y → ℝ) (r : ℕ → Z → ℝ)
    (h : ∀ i ∈ S, ∀ a b, r i (u a b) = f i a * g i b) :
    test (link u x y) T S r = test x T S f * test y T S g := by
  induction ms generalizing S with
  | nil =>
    simp only [test,link,atom_leaf,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i hi => h i hi _ _)
  | cons m ms ih =>
    simp only [test,link,kids_node,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun A hA => ?_)
    rw [Law.raw_avg]
    simp_rw [ih _ _ A (fun i hi => h i (part_sub hA hi)),Law.scale]
    simp only [Law.avg,Finset.sum_mul,mul_assoc]


end
end OddSpin.Layer
