module
public import OddSpin.LocalFields

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Replacing one mark by a packet of independent level signals -/
open Set Moment
variable {ms : List ℝ} {a C : ℝ} {n : ℕ}

def errorMesh (k : ℕ) : ℝ := 520*k^2+3

lemma Rises.one_swap (s : Rises (0::ms)) (ho : ordered ms)
    (y : Mark ms) (he : ∀ t ∈ Ico (0:ℝ) 1, pair (vec y) t = s.up t)
    (ha : Tiny a) (u : Roots ms) (hu : extend u (Kernel.unit (0::ms))=u) :
    |Layer.revenue (extend u (s.chain a 1 0 0)) -
      Layer.revenue (extend u (packet ha y))| ≤ errorMesh (0::ms).length*a^4 := by
  obtain ⟨_,G,hi,hr,hg⟩ := (s.builds ha (levels_of_ordered ho)).cost ho u hu
  let n := (0::ms).length
  let x := posterior u
  have hd : |(∫ t, G t ∂Replica.unit)-dot a (vec x) (vec y)| ≤ bulkErr n a+3*a^2 := by
    rw [← density_avg,←integral_sub hi (density_int _ _ _)]
    apply abs_integral_le_integral_abs.trans
    have hi' := (hi.sub (density_int a x y)).abs
    suffices (∫ t, |G t-density a x y t| ∂Replica.unit) ≤
        ∫ _ : ℝ, bulkErr n a + 3*a^2 ∂Replica.unit by simpa only [integral_const,probReal_univ,
          one_smul] using this
    apply integral_mono_ae hi' (integrable_const _)
    filter_upwards [inside_unit] with t ht
    have h : twice y t = s.up t := he t ht
    have h₁ : |G t - twice x t * s.up t| ≤ bulkErr n a := hg t ht
    have h₂ := rest_bound ha.tail (vec_cube x) (vec_cube y)
    change |G t-density a x y t| ≤ _
    rw [density,h,abs_le]
    rw [abs_le] at h₁ h₂
    constructor <;> linarith
  rw [hr,revenue_add,insert_log _ _ (levels_of_ordered ho) ha]
  rw [show Layer.revenue u-a^2/2*(∫ t, G t ∂Replica.unit) -
    (Layer.revenue u + -(a^2/2)*dot a (vec (posterior u)) (vec y))
    = -(a^2/2)*((∫ t, G t ∂Replica.unit)-dot a (vec x) (vec y)) by unfold x; ring]
  rw [abs_mul,abs_neg,abs_of_nonneg (by positivity : 0≤a^2/2)]
  apply (mul_le_mul_of_nonneg_left hd (by positivity : 0≤a^2/2)).trans
  change _ ≤ errorMesh n*a^4
  rw [show a^2/2*(bulkErr n a+3*a^2) = (errorMesh n*a^4)/2 by
    unfold bulkErr errorMesh; ring]
  exact half_le_self (by unfold errorMesh; positivity)

lemma process_swap (f : Roots ms → ℝ) (x y : Roots ms) (h : ∀ u, extend u (Kernel.unit (0::ms))=u →
    |f (extend u x) - f (extend u y)| ≤ C) (n : ℕ) :
    |f (copies (0::ms) x n) - f (copies (0::ms) y n)| ≤ n*C := by
  suffices hh : ∀ u : Roots ms, extend u (Kernel.unit (0::ms))=u →
      |f (extend u (copies (0::ms) x n))-f (extend u (copies (0::ms) y n))| ≤ n*C by
    simpa only [extend,unit_copies] using hh _ (fuse_unit_unit (0::ms))
  induction n with
  | zero => intros; simp [copies]
  | succ n ih =>
    intro u hu
    let v := extend u (copies (0::ms) x n)
    have hv : extend v (Kernel.unit (0::ms))=v := by
      unfold v extend
      rw [fuse_comm _ _ (Kernel.unit _),←fuse_assoc,fuse_comm _ (Kernel.unit _)]
      exact congrArg (fun w => extend w (copies (0::ms) x n)) hu
    have hw : extend (extend u y) (Kernel.unit (0::ms)) = extend u y := by
      unfold extend
      rw [fuse_comm _ _ (Kernel.unit _),←fuse_assoc,fuse_comm _ (Kernel.unit _)]
      exact congrArg (fun w => extend w y) hu
    have e (z : Roots ms) : extend u (copies (0::ms) z (n+1)) =
        extend (extend u z) (copies (0::ms) z n) := by
      unfold extend
      rw [copies,fuse_comm _ (copies ..),←fuse_assoc]
    have e' (z : Roots ms) :
        extend v z = extend (extend u z) (copies (0::ms) x n) := by
      unfold v extend
      rw [fuse_assoc,fuse_comm _ (copies ..),←fuse_assoc]
    rw [e x,e y,←e' x]
    rw [Nat.cast_succ,show (n+1:ℝ)*C=C+n*C by ring]
    refine (abs_sub_le _ (f (extend v y)) _).trans (add_le_add (h _ hv) ?_)
    rw [e' y]
    exact ih _ hw


lemma all_swap (x y : Roots ms) (h : ∀ u, extend u (Kernel.unit (0::ms))=u →
    |revenue (extend u x) - revenue (extend u y)| ≤ C) (n : ℕ) :
    |revenue (ms:=ms) (copies (0::ms) x n) - revenue (ms:=ms) (copies (0::ms) y n)| ≤ n*C :=
  process_swap revenue x y h n


end
end OddSpin.Layer
