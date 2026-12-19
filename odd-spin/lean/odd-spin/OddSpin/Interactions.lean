module
public import OddSpin.Coordinates

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # The two independent signed marks -/

open Set Moment OneStep
abbrev Spin (ms : List ℝ) := Tower Bool ms
variable {ms : List ℝ} {n k i : ℕ} {A : Team} {T : Shape} {s : ℝ}

def vec (x : Spin ms) := coords x sign

lemma signs (b : Bool) : |sign b| ≤ 1 := (abs_sign _).le
lemma s_square (b : Bool) : sign b * sign b = 1 := by
  cases b <;> norm_num [sign]

lemma vec_cube (x : Spin ms) : Cube (vec x) := coords_cube x signs

def contrast (x y z : Spin ms) (k : ℕ) : Observable := fun n A T =>
  mixed x sign z sign k n A T - mixed x sign y sign k n A T

def slopeMark (x y z : Spin ms) (a : ℝ) (k : ℕ) (T : Shape) :=
  addMark x sign z sign a k T - addMark x sign y sign a k T

lemma contrast_known (x y z : Spin ms) (k : ℕ) : Known ms (contrast x y z k) :=
  (obs_known _ _ _).sub (obs_known _ _ _)

lemma slope_known (x y z : Spin ms) (a : ℝ) (k : ℕ) :
    Reads k ms (slopeMark x y z a k) := by
  intro T U he
  simp only [slopeMark,addMark,response]
  have he' (x : Spin ms) : moment x sign k T = moment x sign k U :=
    moment_reads _ _ _ T U he
  have hx (u : Tower (Bool × Bool) ms) :
      moment u (fun b => sign b.1) k T = moment u (fun b => sign b.1) k U :=
    moment_reads _ _ _ T U he
  rw [he',hx,hx,hx,hx]

lemma contrast_expand (x y z : Spin ms) (hm : Levels 0 ms) (hk : 0<k)
    (ht : s ∈ Ico (0:ℝ) (1/8)) (h : Good k T) :
    HasSum (fun i => (s^2)^(i+1) * coef (contrast x y z k) (degree i) k ∅ T)
      (slopeMark x y z s k T) := by
  have hr := (signed_mixed x z hm signs signs hk ht h).sub (signed_mixed x y hm signs signs hk ht h)
  refine hr.congr_fun fun i => ?_
  unfold contrast
  rw [coef_sub (F:=mixed x sign z sign k) (G:=mixed x sign y sign k)
    (obs_known _ _ _) (obs_known _ _ _) (show smallSet k ∅ by simp [smallSet]),mul_sub]
  rfl

lemma contrast_bd (x y z : Spin ms) (k n : ℕ) (A : Team) (T : Shape) :
    |contrast x y z k n A T| ≤ 2 :=
  (abs_sub _ _).trans ((add_le_add (mixed_bound x z signs signs k n A T)
    (mixed_bound x y signs signs k n A T)).trans_eq (by norm_num))

lemma contrast_mark (x y z : Spin ms) (hm : Allowed ms) (k : ℕ)
    (hs : smallSet n A) (hi : A.card = degree i) (ht : Valid n T) :
    contrast x y z k n A T =
      obs x sign (old k sign) n A T *
        Tree.raw (vec z - vec y) (degree i) (pick A.card (listOf A) T) := by
  have h₁ : Valid (degree i) (pick A.card (listOf A) T) := by
    rw [← hi]; exact ht.pick_valid fun _ h => hs _ (list_mem h)
  have he (w : Spin ms) : stamped w sign n A T =
      Tree.raw (vec w) (degree i) (pick A.card (listOf A) T) := by
    rw [stamped_eq w hm sign hs ht,vec,coord_raw _ _ _ h₁]
    exact congrArg (fun d => moment w sign d (pick A.card (listOf A) T)) hi
  rw [contrast,mixed_eq,mixed_eq,he,he,raw_sub,mul_sub]

lemma contrast_rms (x y z : Spin ms) (hm : Allowed ms) (k : ℕ)
    (hs : smallSet n A) (hi : A.card = degree i) :
    rms (law n) (contrast x y z k n A) ≤
      rms (law (degree i)) (Tree.raw (vec z-vec y) (degree i)) := by
  have hr := raw_test ((vec_cube z).sub (vec_cube y)) (degree i)
  have hl := list_law hs
  have hp : MeasurePreserving (pick A.card (listOf A)) (law n) (law (degree i)) := by
    rwa [← hi]
  rw [← rms_preserve hr hp]
  refine rms_mono ((contrast_known _ _ _ _ _ _ hs).test) (hr.comp hp.measurable) ?_
  filter_upwards [valid_ae n] with T h
  rw [contrast_mark x y z hm k hs hi h,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (obs_le x signs (old_le signs k) n A T)

def term (x y z : Spin ms) (k i : ℕ) := coef (contrast x y z k) (degree i) k ∅

lemma term_reads (x y z : Spin ms) (k i : ℕ) : Reads k ms (term x y z k i) :=
  (contrast_known x y z k).coef (degree i) k ∅ (by simp [smallSet])

lemma term_norm (x y z : Spin ms) (hm : Allowed ms) (hk : 0<k) (i : ℕ)
    {v : Shape → ℝ} (hv : Test v) :
    |pairU k v (term x y z k i)| ≤ cap (degree i) k 0 *
      (rms (law k) v * rms (law (degree i)) (Tree.raw (vec z-vec y) (degree i))) := by
  have hb : smallSet k ∅ := by simp [smallSet]
  apply paired_bound (contrast_known x y z k) (rms_nn ..) _ hk hb hv
  intro n A hs hi
  exact contrast_rms x y z hm k hs (by simpa using hi)

lemma term_bd (x y z : Spin ms) (k i : ℕ) (ht : Good k T) :
    |term x y z k i T| ≤ cap (degree i) k 0 * 2 :=
  each_bound (by norm_num) (fun _ _ _ _ U _ => contrast_bd x y z k _ _ U)
    (by simp [smallSet]) ht


end
end OddSpin.Layer
