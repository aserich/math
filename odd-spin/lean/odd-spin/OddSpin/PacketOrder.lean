module
public import OddSpin.PoissonPath

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # A common almost-sure support for vanishing amplitudes -/
open Join
open scoped NNReal
variable {X Y : Type} {ms : List ℝ} {a b : ℝ}

lemma range_of_avg (P : Law X) (g : X → Prop)
    (h : ∀ f : X → ℝ, (∀ x, g x → f x=0) → P.avg f=0) (i : Fin P.n) : g (P.val i) := by
  classical
  by_contra he
  let f : X → ℝ := fun x => if g x then 0 else 1
  have hn (j : Fin P.n) : 0 ≤ P.w j * f (P.val j) :=
    mul_nonneg (P.pos j).le (by unfold f; split <;> norm_num)
  have hp : 0 < P.w i * f (P.val i) := by simpa [f,he] using P.pos i
  exact ((hp.trans_le (Finset.single_le_sum (fun j _ => hn j)
    (Finset.mem_univ i))).ne' (h f (fun x hx => by simp [f,hx])))

lemma map_all (P : Law X) (u : X → Y) (g : Y → Prop) (h : ∀ x, g (u x))
    (i : Fin (P.map u).n) : g ((P.map u).val i) := by
  apply range_of_avg
  intro f hf
  simp only [Law.map_avg, hf _ (h _), Law.const]

lemma encode_bound {t : ℝ} (h : |t|<1) (ht : |t| ≤ 1/2) (ms : List ℝ) (x : Trial ms) :
    bounded 1 ms (encode h ms x) := by
  induction ms with
  | nil =>
    have hi := Real.add_one_le_exp 1
    have hb : Real.exp (-1) ≤ 1/2 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h₁ : |t * pol x| ≤ 1/2 := by rw [abs_mul]; nlinarith [pol_abs x,abs_nonneg t]
    rw [abs_le] at h₁
    simp only [encode,bounded,field]; constructor <;> constructor <;> linarith
  | cons m ms ih =>
    change ∀ i, bounded 1 ms (((kids x).map (encode h ms)).val i)
    exact map_all _ _ _ ih

lemma packet_support (ha : Tiny a) (y : Mark ms) : supported 1 ms (packet ha y) := by
  apply range_of_avg
  intro f hf
  rw [packet_avg,plus,minus,encode,encode,Law.map_avg,Law.map_avg]
  have hp := encode_bound ha.abs (by rw [abs_of_pos ha.1]; linarith [ha.2]) ms
  have hn := encode_bound (t:=-a) (by rw [abs_neg]; exact ha.abs)
    (by rw [abs_neg,abs_of_pos ha.1]; linarith [ha.2]) ms
  simp only [hf _ (hp _),hf _ (hn _),Law.const]
  norm_num

abbrev bags (ha : Tiny a) (hb : Tiny b) (y z : Mark ms) : Counts → Roots ms :=
  lists ms (packet ha y) (packet hb z)

def profits (ha : Tiny a) (hb : Tiny b) (y z : Mark ms) (n : Counts) :=
  revenue (bags ha hb y z n)

lemma profits_eq (ho : ordered ms) (ha : Tiny a) (hb : Tiny b) (y z : Mark ms) :
    profits ha hb y z = star ms (packet ha y) (packet hb z) := by
  unfold profits revenue
  rw [price_eq ho]
  rfl

lemma profits_lips (ho : ordered ms) (ha : Tiny a) (hb : Tiny b) (y z : Mark ms) :
    Lips 1 (profits ha hb y z) := by
  rw [profits_eq ho]
  exact lips (left_bound ho (packet_support _ _) _) (right_bound ho _ (packet_support _ _))

lemma profits_concave (ho : ordered ms) (ha : Tiny a) (y z : Mark ms) (d : ℝ≥0) :
    ConcaveOn ℝ (Set.Icc (0:ℝ) 1) (Join.curve d d (profits ha ha y z)) := by
  rw [profits_eq ho]
  exact poisson_concave ho (packet_support _ _) (packet_support _ _) (packet_symm _ _)
    (packet_symm _ _) d


end
end OddSpin.Layer
