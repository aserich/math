module
public import Bethe.Transform

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T : Tree} {c W L s t : ℝ} {d k r n : ℕ} {x y : T.V → ℝ}


open Transform
variable {u : T.V → ℕ → ℝ}

theorem BP.detect_prob (h : T.BP c x u) (hc : 0 < c) (h1 : c < 1)
    (hb : ∀ v, T.b v = 0) (n : ℕ) :
    ∀ᵐ v ∂T.μ, ∀ i ∈ T.ports v, detect c (u v i) ≤ T.probability hc n v i := by
  induction n with
  | zero =>
    exact Eventually.of_forall fun v i _ => by
      rw [T.prob_zero];exact sub_le_self _ (exp_pos _).le
  | succ n ih =>
    filter_upwards [h.solved.eqn,T.ae_move h.nonneg,T.ae_move ih] with v hv hn hp i hi
    rw [hv i hi,update,hb,zero_add,T.prob_step,young,detect,sub_le_sub_iff_left,
      Finset.mul_sum,Real.exp_sum]
    refine Finset.prod_le_prod₀ ?_ ?_
    · intro j _
      apply sub_nonneg.mpr
      exact mul_le_of_le_one_left (show 0 ≤ T.flip (T.probability hc n) v j from measureReal_nonneg)
        (theta_unit hc (T.hw _ _)).2 |>.trans measureReal_le_one
    intro j hj
    have hj' := (mem_erase.mp hj).2
    have hk := T.incidence _ _ hj'
    have h₀ : 0 ≤ T.flip u v j := hn j hj' _ hk
    have he := (detect_le hc h1 (T.hw v j) h₀).trans (mul_le_mul_of_nonneg_left
      (hp j hj' _ hk) (theta_unit hc (T.hw v j)).1)
    exact sub_le_comm.mp he

theorem BP.extinct (h : T.BP c x u) (hc : 0 < c) (h1 : c < 1)
    (hb : ∀ v, T.b v = 0) (h0 : T.percolation hc = 0) :
    (∀ᵐ v ∂T.μ, ∀ i ∈ T.ports v, u v i = 0) ∧ (∀ᵐ v ∂T.μ, x v = floorProb c) := by
  have hh : ∀ᵐ v ∂T.μ, ∀ i ∈ T.ports v, u v i = 0 := by
    filter_upwards [ae_all_iff.mpr (h.detect_prob hc h1 hb),h.nonneg,
      (T.no_survival_iff hc).mp h0] with v hv hn hp i hi
    exact detect_zero hc h1 (hn i hi)
      ((ge_of_tendsto' (T.prob_limit hc v i) (fun n => hv n i hi)).trans
        ((T.survives_le hc v i).trans_eq hp))
  refine ⟨hh,?_⟩
  filter_upwards [h.root,T.ae_move hh] with v hv hm
  have he (j) (hj : j ∈ T.ports v) : T.receive c u v j = 0 := by
    rw [receive,flip,hm j hj _ (T.incidence _ _ hj),g_zero]
  rw [hv,total,hb,star,sum_eq_zero he,zero_add,spin_zero]

theorem value_ae (he : x =ᵐ[T.μ] y) : T.value c x = T.value c y := by
  apply integral_congr_ae
  filter_upwards [he,T.ae_move he] with v hv hm
  have hh : T.star (T.edge c x) v = T.star (T.edge c y) v :=
    T.star_eq fun i hi => by rw [edge,edge,hv,hm i hi]
  rw [utility,utility,hh,vertex,vertex,hv]

def baseBond (c w : ℝ) := log ((1+w/(1+c))/(1+w))
def B₀ (T : Tree) (c : ℝ) := log (1+c) + (∫ v, T.star (fun v i => baseBond c (T.w v i)) v ∂T.μ)/2

open Channel

theorem floor_edge {w : ℝ} (hc : 0 < c) (hw : 0 ≤ w) :
    K c w (floorProb c) (floorProb c) = baseBond c w := by
  have hp : plus w (floorProb c) = 1+w/(1+c) := by unfold plus floorProb;ring
  have hn : minus c w (floorProb c) = 1+w/(1+c) := by
    unfold minus floorProb;field_simp;ring
  rw [K,Fit.exact_L hc hw (floor_fit hc w),M,same_floor hc,
    show 1+w*floorProb c = _ from hp,shift,hn,hp,div_self (by positivity),log_one,
    baseBond,log_div (by positivity) (by positivity)]
  ring

theorem floor_value (hc : 0 < c) (hW : T.Bounded W) (hf : T.FiniteMean) (hb : ∀ v, T.b v = 0) :
    T.value c (fun _ => floorProb c) = T.B₀ c := by
  have hx : T.Trial c (fun _ => floorProb c) := ⟨measurable_const,fun _ => floor_allowed hc⟩
  have he : T.vertex c (fun _ => floorProb c) = fun _ => log (1+c) := by
    funext v
    rw [vertex,hb,site,← spin_zero,← site_spin hc,exp_zero]
  unfold value utility
  rw [integral_add (hx.vertex_int hc hW) ((hx.edge_int hc hW hf).div_const 2),integral_div,
    he,integral_const,probReal_univ,one_smul]
  simp only [star,edge,floor_edge hc (T.hw _ _),B₀]

theorem bethe_of_extinction (hc : 0 < c) (h1 : c < 1)
    (hW : T.Bounded W) (hf : T.FiniteMean) (hb : ∀ v, T.b v = 0) (h0 : T.percolation hc = 0) :
    T.bethe c = T.B₀ c := by
  obtain ⟨z,hz⟩ := greatest_exists hc hW
  have he := (hz.bp hc hW).extinct hc h1 hb h0
  rw [bethe_eq hc hW,← hz.1.value hc hW hf,value_ae (y:=fun _ => floorProb c) he.2,
    floor_value hc hW hf hb]

end
end Bethe.Tree
