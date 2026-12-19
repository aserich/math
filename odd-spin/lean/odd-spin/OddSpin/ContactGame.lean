module
public import OddSpin.ApproximateGames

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


/-! # Balance in the finite game implies the moment fixed-point equation

The uniform single-control error may be tested against a whole menu.
Pass first to the limit on each finite test, then use density twice,
at the incoming law and its response. -/
open Moment
variable {k : ℕ} {l : ℕ → ℕ} {W : ∀ j, Stationary.Trial (l j)}
  {β c : ℝ} {d : ℝ≥0} {x : Box forest}

lemma partners_limit (k : ℕ) (hx : x ∈ domain)
    (hu : Approaches (fun j => (row (W j)).box) x) :
    Approaches (fun j => (path ((W j).partners k)).box) (x^k) := by
  intro i
  exact (app_power (fun j => (row (W j)).cube) hx.1 hu k i).congr'
    (Eventually.of_forall fun j => (dist_congr (partners_pow (W j) k) _ _).symm)

lemma tested (hk : 0<k) (hc : 0 ≤ c) (ha : Tiny (Real.tanh β))
    (h : calibrated k d c (Real.tanh β)) (hl : Tendsto l atTop atTop)
    (hb : ∀ ε : ℝ, 0<ε → ∀ᶠ j in atTop, Stationary.Balanced d (signedTable k β) (W j) ε)
    (hx : x ∈ domain) (hu : Approaches (fun j => (row (W j)).box) x)
    (v : Record) :
    dot (Real.tanh β) (R c (Real.tanh β) (x^k)) v.box = dot (Real.tanh β) x v.box := by
  obtain ⟨N,hN⟩ : ∃ N : ∀ L, Menu L k, Approaches (fun L => (path (N L)).box) v.box := by
    cases k with
    | zero => omega
    | succ k => exact approximate_menu k v
  let V := fun j => path ((W j).partners k)
  have he := domain_pow hx k hk
  have hf := (solution_graph hc ha he).out_limit (u:=V) hc (partners_limit k hx hu)
  have hv : Approaches (fun j => (path (N (l j))).box) v.box := fun i => (hN i).comp hl
  have ht := ((dot_limit ha (fun j => ((V j).out_mem c ha).1)
    (fun j => (path (N (l j))).cube) (mark hc ha he).1 v.cube hf hv).sub
      (dot_limit ha (fun j => (row (W j)).cube) (fun j => (path (N (l j))).cube)
        hx.1 v.cube hu hv)).const_mul (-(Real.tanh β^2/2))
  have hz : |-(Real.tanh β^2/2) * (dot (Real.tanh β) (R c (Real.tanh β) (x^k)) v.box -
      dot (Real.tanh β) x v.box)| ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    rw [zero_add]
    exact le_of_tendsto ht.abs ((hb ε hε).mono fun j hj => balance ha h _ hj (N (l j)))
  have hp := ha.1
  exact sub_eq_zero.mp ((mul_eq_zero.mp (abs_nonpos_iff.mp hz)).resolve_left (neg_ne_zero.mpr (div_ne_zero (pow_ne_zero _ hp.ne') two_ne_zero)))

lemma identify {a : ℝ} (ha : Tiny a) {y : Box forest} (hx : x ∈ domain) (hy : y ∈ domain)
    (h : ∀ v : Record, dot a x v.box = dot a y v.box) : Same x y := by
  have he (v : Box forest) (hv : v ∈ domain) : dot a x v = dot a y v := by
    obtain ⟨s,hs⟩ := hv.2.2
    exact tendsto_nhds_unique
      ((dot_limit ha (fun _ => hx.1) (fun i => (s i).cube) hx.1 hv.1 (constant_approaches _) hs).congr'
        (Eventually.of_forall fun i => h (s i)))
      (dot_limit ha (fun _ => hy.1) (fun i => (s i).cube) hy.1 hv.1 (constant_approaches _) hs)
  apply ae_eq_of_zero ha.open hx.1 hy.1
  rw [Moment.sq,dot_sub ha.open hx.1 hy.1 (hx.1.sub hy.1),dot_comm _ x,dot_comm _ y,
    dot_sub ha.open hx.1 hy.1 hx.1,dot_sub ha.open hx.1 hy.1 hy.1,he x hx,he y hy,
    sub_self,sub_self,sub_self]

theorem limit_point (hk : 0<k) (hc : 0 ≤ c) (hd : 0<d) (ha : Tiny (Real.tanh β))
    (h : calibrated k d c (Real.tanh β)) :
    ∃ x ∈ domain, Same (R c (Real.tanh β) (x^k)) x ∧
      value k d β = Moment.game k c (Real.tanh β) (S c (Real.tanh β)) x (x^k) := by
  obtain ⟨l,U,hl,hf,hb⟩ := witnesses k hd β
  obtain ⟨x,hx,φ,hφ,hu⟩ := domain_compact (fun i => (row (U i)).box) (fun i => (row (U i)).mem)
  let W := fun j => U (φ j)
  have hw : Approaches (fun j => (row (W j)).box) x := hu
  have hr := domain_pow hx k hk
  refine ⟨x,hx,identify ha (mark hc ha hr) hx
    (tested hk hc ha h (hl.comp hφ.tendsto_atTop)
      (fun ε he => hφ.tendsto_atTop.eventually (hb ε he)) hx hw),?_⟩
  have hg := star_game_limit hc ha k (fun j => (row (W j)).mem)
    (fun j => (path ((W j).partners k)).mem) hx hr hw (partners_limit k hx hw)
  exact tendsto_nhds_unique ((hf.comp hφ.tendsto_atTop).congr'
    (Eventually.of_forall fun j => diagonal hc ha h (W j))) hg


end
end OddSpin.Link
