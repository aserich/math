module
public import OddSpin.LogMoment

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Cancellation of the odd coefficients by the coupling sign -/

open Set
variable {X : Type} {ms : List ℝ} {D : X → ℝ} {t : ℝ} {n : ℕ} {T : Shape}

lemma pair_sum {f : ℕ → ℝ} {s : ℝ} (h : HasSum f s) :
    HasSum (fun i => f (2*i)+f (2*i+1)) s := by
  have a := (h.summable.comp_injective (show Function.Injective (fun i : ℕ => 2*i)
    from fun _ _ he => by dsimp at he; omega)).hasSum
  have b := (h.summable.comp_injective (show Function.Injective (fun i : ℕ => 2*i+1)
    from fun _ _ he => by dsimp at he; omega)).hasSum
  rw [h.unique (HasSum.even_add_odd a b)]
  exact a.add b

lemma test_scalar (x : Tower X ms) (hm : Allowed ms) (h : Valid n T)
    {S : Team} (hs : smallSet n S) (w : ℕ → ℝ) (f : ℕ → X → ℝ) :
    test x T S (fun i z => w i*f i z) = (∏ i ∈ S, w i) * test x T S f := by
  induction ms generalizing S with
  | nil => exact Finset.prod_mul_distrib
  | cons m ms ih =>
    rw [test,test,← (covers h hm.head hs).prod w,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun A ha => ?_
    simp only [ih _ hm.tail (hs.sub (part_sub ha)),Law.scale]

lemma moment_mul (x : Tower X ms) (hm : Allowed ms) (h : Valid n T)
    (w : ℝ) (f : X → ℝ) :
    moment x (fun z => w*f z) n T = w^n * moment x f n T := by
  simpa only [moment,Finset.prod_const,Finset.card_range] using
    test_scalar x hm h (range_small n) (fun _ => w) (fun _ => f)

lemma power_mul (x : Tower X ms) (hm : Allowed ms) (w : ℝ) (f : X → ℝ) (n : ℕ) :
    power x (fun z => w*f z) n = w^n * power x f n := by
  rw [power,power,← integral_const_mul]
  exact integral_congr_ae ((valid_ae n).mono fun T ht => moment_mul x hm ht w f)

def signedLog (x : Tower X ms) (D : X → ℝ) (t : ℝ) :=
  (score x (increment D t) + score x (increment (fun a => -D a) t))/2

lemma signedSeries (x : Tower X ms) (hm : Levels 0 ms) (hd : ∀ a, |D a| ≤ 1)
    (ht : t ∈ Ico (0:ℝ) (1/8)) :
    HasSum (fun i : ℕ => -(t^2/2) * ((t^2)^i/(i+1:ℝ) * power x D (2*(i+1)))) (signedLog x D t) := by
  have h := pair_sum (((logSeries x hm hd ht).add
    (logSeries x hm (D:=fun a => -D a) (by simpa) ht)).div_const 2)
  refine HasSum.congr_fun h ?_
  intro i
  have hneg (n : ℕ) : power x (fun a => -D a) n = (-1:ℝ)^n * power x D n := by
    simpa using power_mul x hm.ok (-1) D n
  simp only [logTerm,hneg,pow_succ,pow_mul]
  rw [show 2*i+1+1 = 2*(i+1) by omega]
  push_cast
  field_simp
  ring


end
end OddSpin.Layer
