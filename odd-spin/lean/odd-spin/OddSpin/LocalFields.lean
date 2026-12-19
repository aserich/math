module
public import OddSpin.Signals

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # First-order local field price in an arbitrary environment -/
open Real Set OneStep Moment
variable {ms : List ℝ} {a t : ℝ} {n : ℕ} {w : ℝ → ℝ}

lemma packet_eq (ha : Tiny a) (v : Mark ms) (y : Roots ms)
    (hp : plus ha v=y) (hn : minus ha v=y) : packet ha v = y := by
  apply Law.eq (by simp [packet]) (by rw [← hp]; simp [plus,encode])
  intro f
  rw [packet_avg,hp,hn]; ring

def density (a : ℝ) (x y : Mark ms) (t : ℝ) :=
  twice x t * twice y t + Moment.rest a (vec x) (vec y)

lemma density_int (a : ℝ) (x y : Mark ms) : Integrable (density a x y) Replica.unit :=
  (((vec_cube x).prod (vec_cube y)).int 0).add (integrable_const _)

lemma density_avg (a : ℝ) (x y : Mark ms) :
    (∫ t, density a x y t ∂Replica.unit) = dot a (vec x) (vec y) := by
  have h : Integrable (fun t => twice x t*twice y t) Replica.unit :=
    ((vec_cube x).prod (vec_cube y)).int 0
  unfold density
  rw [integral_add h (integrable_const _),integral_const,probReal_univ,one_smul]
  change slotProd (vec x) (vec y) 0 + Moment.rest a (vec x) (vec y) = _
  unfold Moment.rest; ring

lemma density_bound (ha : Tiny a) (x y z : Mark ms) {d v : ℝ}
    (hx : |twice x t - twice z t| ≤ d)
    (hy : |twice y t - v| ≤ 2*a^2) :
    |density a x y t - twice z t * v| ≤ d+5*a^2 := by
  have h₁ := rest_bound ha.tail (vec_cube x) (vec_cube y)
  have h₂ : |twice y t| ≤ 1 := (vec_cube y).bd 0 t
  have h₃ : |twice z t| ≤ 1 := (vec_cube z).bd 0 t
  have h₄ : |(twice x t-twice z t)*twice y t| ≤ d := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) h₂).trans hx
  have h₅ : |twice z t*(twice y t-v)| ≤ 2*a^2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h₃).trans hy
  unfold density
  rw [abs_le] at h₁ h₄ h₅ ⊢
  constructor <;> linarith

def bulkErr (n : ℕ) (a : ℝ) := 520*n^2*a^2

lemma Builds.cost (ho : ordered ms) {ha : Tiny a} {x : Hier (0::ms)}
    (hb : Builds ha (0::ms) n x w) (u : Roots ms)
    (hu : extend u (Kernel.unit (0::ms))=u) :
    (∀ t ∈ Ico (0:ℝ) 1,
     |twice (posterior (extend u x)) t-twice (posterior u) t| ≤ n*(512*a^2)) ∧
    ∃ G : ℝ → ℝ, Integrable G Replica.unit ∧
      revenue (extend u x) = revenue u - (a^2/2)*(∫ t, G t ∂Replica.unit) ∧
      ∀ t ∈ Ico (0:ℝ) 1,
        |G t-twice (posterior u) t*w t| ≤ bulkErr n a := by
  induction hb with
  | start =>
    rw [hu]
    exact ⟨by simp,fun _ => 0,integrable_const _,by simp,by simp [bulkErr]⟩
  | @next n x y w prev v z hv hp hn hz ih =>
    obtain ⟨hpost,G,hi,he,hG⟩ := ih
    have ef : extend u (fuse (0::ms) x y) = extend (extend u x) (packet ha v) := by
      rw [packet_eq ha v y hp hn]
      exact (fuse_assoc ..).symm
    rw [ef]
    constructor
    · intro t ht
      have hp' : |twice (posterior (extend (extend u x) (packet ha v))) t -
          twice (posterior (extend u x)) t| ≤ 512*a^2 := by
        simpa only [show (2:ℝ)^2*128=512 by norm_num,twice] using
          post_bound ho ha (extend u x) v (by decide : 0<2) (duo_good ht)
      refine (abs_sub_le _ (twice (posterior (extend u x)) t) _).trans ?_
      push_cast
      exact (add_le_add hp' (hpost _ ht)).trans_eq (by ring)
    let r := posterior (extend u x)
    refine ⟨fun t => density a r v t + G t,(density_int _ _ _).add hi,?_,?_⟩
    · rw [integral_add (density_int _ _ _) hi,density_avg,revenue_add,
        insert_log _ _ (levels_of_ordered ho) ha,he]
      unfold r; ring
    intro t ht
    have h₁ := density_bound ha r v (posterior u) (hpost t ht) (hz t ht)
    have h₂ := hG t ht
    unfold bulkErr at *
    push_cast
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith [sq_nonneg a,mul_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n) (sq_nonneg a)]


end
end OddSpin.Layer
