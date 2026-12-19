module
public import OddSpin.MovingTilt
public import OddSpin.MarkedResponse

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Convergence of all prescribed-path moments on a fixed mesh -/
open Heat Set Real OneStep
variable {ms : List ℝ} {a c : ℝ} {n k : ℕ} {T : Shape} {A : Team}

lemma law_shifted {X Y : Type} (P : Law X) (m : ℝ) (v : Y → ℝ)
    (u : X → Y) (g : Y → ℝ) (b : ℝ) :
    (weighted (P.map u) m v).avg g =
      (P.avg fun x => exp (m*(v (u x)+b))*g (u x)) /
        (P.avg fun x => exp (m*(v (u x)+b))*1) := by
  rw [weighted_eq,norm]
  simp only [Law.map_avg,mul_add,exp_add,mul_one]
  simp_rw [mul_comm _ (exp (m*b)),mul_assoc (exp (m*b)),Law.scale]
  rw [mul_div_mul_left _ _ (exp_pos _).ne']

def Rises.jointTest (s : Rises ms) (c : ℝ) (b : ℕ → ℝ) (T : Shape) (A : Team)
    (n : ℕ) (x : ℝ) :=
  test (post ms (s.chain (amp c n) n x (b n))) T A (fun _ => sign)

def budget (c : ℝ) (b : ℕ → ℝ) (q : Coeff) (n : ℕ) :=
  b n + n*offset (stepSize (amp c n) q)

lemma Rises.next_test (s : Rises ms) (m q : Coeff) (c : ℝ) (b : ℕ → ℝ)
    (T : Shape) (A : Team) (n : ℕ) (x : ℝ) :
    (s.push m q).jointTest c b T A n x =
      ∏ B ∈ parts T m A, s.grab c (budget c b q) m q (s.jointTest c (budget c b q) T B) n x := by
  rw [jointTest,chain,post,test,kids_node]
  apply Finset.prod_congr rfl
  intro B hB
  rw [Law.map_avg,law_shifted _ _ _ _ _ (budget c b q n + c*s.total/2)]
  rfl

theorem Rises.joint_limit (s : Rises ms) (hc : 0<c) (b : ℕ → ℝ)
    (ht : Good k T) (hs : smallSet k A) :
    Moving atTop (s.jointTest c b T A) (s.white c T A) := by
  induction s generalizing A b with
  | nil =>
    intro x
    simp only [jointTest,chain,post,thermal_test _ ht hs,post_mean,exp_mean,white]
    exact ((tanh_cont.tendsto x).comp tendsto_snd).pow _
  | @push m q ms s ih =>
    intro x
    simp only [next_test,white]
    apply tendsto_finsetProd
    intro U hu
    exact s.grab_limit hc _ m q (ih _ (hs.sub (part_sub hu))) (s.white_spec c T U).1
      (fun _ _ => test_unit _ _ (fun _ _ => signs)) (s.white_spec c T U).2 _

def Rises.spin (s : Rises ms) (c : ℝ) (k : ℕ) (T : Shape) :=
  s.white c T (Finset.range k) 0

lemma Rises.walk_limit (s : Rises (0::ms)) (hc : 0<c) (ht : Good k T) :
    Tendsto (fun n => moment (posterior (ms:=ms) (s.chain (amp c n) n 0 0)) sign k T)
      atTop (𝓝 (s.spin c k T)) :=
  by
    have hh := (s.joint_limit hc (fun _ => 0) ht (range_small k) 0).comp
      (show Tendsto (fun n : ℕ => (n,(0:ℝ))) atTop (atTop ×ˢ 𝓝 0) from
        tendsto_id.prodMk tendsto_const_nhds)
    change Tendsto (fun n => s.jointTest c (fun _ => 0) T (Finset.range k) n 0)
      atTop (𝓝 (s.white c T (Finset.range k) 0))
    exact hh


end
end OddSpin.Layer
