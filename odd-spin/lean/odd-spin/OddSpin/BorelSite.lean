module
public import OddSpin.BorelFees

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Literal
noncomputable section
open OddSpin.Tree OddSpin.OneStep OddSpin.Layer Set


/-! # Passing from atomic site terms to arbitrary uniform-seed trials

All hierarchies use the same summable bound. No uniformity in the
depth or the location of the levels is needed to exchange the two
limits here. -/
open Kernel Moment ProbabilityTheory
variable {ms : List ℝ} {a b c : ℝ} {k n : ℕ}

lemma price_unit (ms : List ℝ) : price ms (Kernel.unit ms) = 0 := by
  induction ms with
  | nil => simp [price,Kernel.unit,Kernel.mass,show (1:ℝ)+1=2 by norm_num]
  | cons m ms ih =>
    rw [price,Kernel.unit,free,Layer.norm]
    simp [ih]

lemma packet_bound (ho : ordered ms) (ha : Tiny a) (y : Layer.Mark ms) (n : ℕ) :
    |revenue (copiesOf ha y n)| ≤ n*a^2 := by
  induction n with
  | zero =>
    simp [copiesOf,copies,revenue,Kernel.unit,price_unit]
  | succ n ih =>
    have h := profit_bound ho ha (copiesOf ha y n) y
    have hu : copiesOf ha y (n+1) = Layer.extend (copiesOf ha y n) (packet ha y) := rfl
    rw [hu,Nat.cast_succ,add_mul,one_mul]
    exact (abs_le.mpr (by constructor <;> linarith [abs_le.mp h,abs_le.mp ih]))

theorem fee_star (ho : ordered ms) (hc : 0 ≤ c) (ha : Tiny a) (x : Nested (mesh ms)) :
    (∫ n, fee a x n ∂poissonMeasure (intensity c a)) = S c a (borelBox x) := by
  obtain ⟨z,hz⟩ := atomic_seq x
  have ht := (solution_graph hc ha (borel_mem ho x)).star_limit
    (u:=fun j => ⟨ms,ho,z j⟩) hc (borel_app hz)
  refine tendsto_nhds_unique ?_ ht
  change Tendsto (fun j => value c ha (z j)) atTop _
  unfold value
  apply tendsto_integral_of_dominated_convergence (fun n : ℕ => (n:ℝ)*a^2)
  · exact fun _ => .of_discrete
  · exact (poisson_first _).mul_const _
  · intro j
    filter_upwards with n
    exact (Real.norm_eq_abs _).trans_le (packet_bound ho ha _ _)
  filter_upwards with n
  exact (((fee_cont ha n).tendsto x).comp hz).congr'
    (Eventually.of_forall fun j => fee_atomic ha (z j) n)

theorem site_value (X : Literal.Trial) {x : Nested (mesh X.levels)}
    (h : Represents (0::X.levels) X.spin x) (hc : 0 ≤ c) (ha : Tiny a) (hk : 0<k) :
    (∫ n, degreeValue X k a n ∂poissonMeasure (intensity c a)) =
      S c a ((borelBox x)^k) := by
  have ho := X.ladder.ordered le_rfl
  simp_rw [degreeValue_eq X h ha]
  rw [fee_star ho hc ha]
  exact tendsto_nhds_unique tendsto_const_nhds
    (star_limit hc ha (fun _ => borel_mem ho (multiply k x)) (domain_pow (borel_mem ho x) k hk)
      ((constant_approaches _).same (times_box k x)))

/-- The diagonal game at the actual prescribed-tree moments of any
trial is the literal backward recursion on independent uniforms. -/
theorem mesh_identity {X : Literal.Trial} {x : Box forest}
    (h : RepresentsBox X x) (ha : Tiny a) (hk : 0<k)
    (hc : c = (↑(k+1:ℕ) : ℝ) * b^2) :
    J X (k+1) b a = game k c a (S c a) x (x^k) := by
  obtain ⟨y,hy,rfl⟩ := h
  have hg : 0 ≤ c := by rw [hc]; positivity
  have hr : intensity c a = rate (k+1) b a := by rw [intensity,rate,hc,mul_div_assoc]
  rw [J,Nat.add_sub_cancel,←hr,site_value X hy hg ha hk,bond_value X hy ha,dot_one,
    game,hc]
  push_cast
  have := ha.1
  field_simp
  ring


end
end OddSpin.Literal
