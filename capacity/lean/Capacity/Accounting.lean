module

public import Capacity.Complete

/-! Identification with the site plus check minus edge entropy formula.
A check uses its entire vector of independent local inputs and reports
their separate observations and the value of the parity. -/
@[expose] public section
namespace Capacity
open Filter Finset
open scoped Topology
noncomputable section

namespace Ch
variable {I : Type} [Fintype I] [DecidableEq I] (x : I → BC)

def sensors : Ch (I → B₂) := ⟨Data x,inputData x⟩

theorem sensor_output : (truth I).bind (sensors x).law = feeds x :=
  FD.pi_bind (fun _ ↦ fair) (fun i ↦ (x i).law)

theorem sensor_posterior (y : Data x) (hy : 0 < feeds x y) :
    (truth I).post (sensors x).law y = givenData x y := by
  ext a
  apply mul_left_cancel₀ hy.ne'
  rw [data_bayes,← sensor_output]
  exact FD.bayes _ _ _ _

theorem sensor_before : (sensors x).residual (truth I) = ∑ i,(x i).residual fair := by
  rw [residual_post,sensor_output]
  refine Eq.trans (FD.agree_pos _ (g:=fun y ↦ (givenData x y).ent)
    (fun y hy ↦ congrArg FD.ent (sensor_posterior x y hy))) ?_
  simp only [givenData,FD.ent_pi,FD.sum]
  exact Fintype.sum_congr _ _ fun i ↦
    (FD.pi_E_coord (fun j ↦ (x j).observed) i (fun v ↦ ((x i).posterior v).ent)).trans (residual_post fair (x i)).symm

theorem parity_gain :
    (see par).gain (truth I) (sensors x) = (check x).residual fair := by
  rw [gain_post,sensor_output,residual_check]
  apply FD.agree_pos
  intro y hy
  rw [info_see,sensor_posterior x y hy]

def joint (x : I → BC) := ((sensors x).pair (see par)).residual (truth I)

theorem joint_identity :
    joint x = (∑ i,(x i).residual fair) - (check x).residual fair := by
  rw [← sensor_before,← parity_gain,joint,gain,residual,residual]
  ring

end Ch

namespace Row

theorem check_entropy (x : PairList) :
    Ch.joint (incoming x) =
      16*(x false).residual fair + 16*(x true).residual fair - cost x := by
  rw [Ch.joint_identity,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [incoming,cost,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

theorem total_correlation (x : PairList) :
    corr x = 16*post x false + 16*post x true - Ch.joint (incoming x) := by
  rw [check_entropy,corr,totalCorrelation,post,post,post_p,post_v,
    cost_eq,Ch.spectrum_H,Ch.spectrum_H]

end Row

namespace Layout
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Layout ι} {Q : Ch P.Visible}

def siteCheckEdge (P : Layout ι) (Q : Ch P.Visible) (x y : Messages ι) :=
  (P.G Q y + ∑ i,(P.k i:ℝ)*P.h y i) +
  (∑ i,(P.n i:ℝ)*Ch.joint (Row.incoming (x i))) -
  P.weigh fun i b ↦ ((x i b).pair (y i b)).residual fair

theorem siteCheckEdge_eq (P : Layout ι) (Q : Ch P.Visible) (x y : Messages ι) :
    P.siteCheckEdge Q x y = P.H₀-(P.R Q y + P.V x - P.U y x) := by
  have he (i : ι) : (P.n i:ℝ)*Ch.joint (Row.incoming (x i)) -
      16*P.n i*(∑ b,((x i b).pair (y i b)).residual fair) =
      16*(P.n i:ℝ)*(∑ b,(y i b).gain fair (x i b)) - P.n i*Row.cost (x i) := by
    rw [Row.check_entropy,Fintype.sum_bool,Fintype.sum_bool]
    unfold Ch.gain Ch.residual
    ring
  rw [siteCheckEdge,U,V,weigh,weigh,site_identity,add_sub_assoc,← sum_sub_distrib]
  simp_rw [he,sum_sub_distrib]
  ring

theorem Progressive.entropy_lim (A : P.Progressive Q) :
    Tendsto (fun n ↦ P.siteCheckEdge Q (A.x n) (A.y n)) atTop (𝓝 (P.H₀-A.cost)) := by
  simp_rw [siteCheckEdge_eq]
  exact tendsto_const_nhds.sub A.value_lim

namespace Fixed
variable (t : P.Fixed Q)

def edge (i : ι) (b : Bool) := ((t.x i b).pair (t.y i b)).residual fair

theorem edge_eq (i : ι) (b : Bool) : t.edge i b = Row.post (t.x i) b :=
  Ch.agree_residual ⟨le_rfl,le_rfl⟩ ⟨t.D.1 i b,t.D.2 i b⟩

def betheEntropy := P.siteCheckEdge Q t.x t.y

theorem accounting : t.betheEntropy = P.H₀-P.Ψ Q t := P.siteCheckEdge_eq Q t.x t.y

end Fixed

theorem entropy_maximum (P : Layout ι) (Q : Ch P.Visible) :
    ∃ S₀ : Finset ι, (∀ S,P.slack Q S₀ ≤ P.slack Q S) ∧
      IsGreatest (Set.range (fun t : P.Fixed Q ↦ t.betheEntropy)) (-P.slack Q S₀) := by
  obtain ⟨S,hS,ho,_⟩ := P.optimum Q
  refine ⟨S,hS,⟨⟨P.point Q S,?_⟩,?_⟩⟩
  · exact (P.point Q S).accounting.trans (by rw [P.point_cost];ring)
  rintro _ ⟨t,rfl⟩
  have h := ho.2 (Set.mem_range_self t)
  exact t.accounting.trans_le (by linarith only [h])

end Layout
end
end Capacity
