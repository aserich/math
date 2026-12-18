module
public import Bethe.Clean

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal


namespace Graph

variable {G : Graph} {d r R : ℕ} {δ : ℝ}

theorem clean_lift (hd : G.bounded d) (r R : ℕ) (hδ : 0 < δ) :
    ∃ (m : ℕ) (_ : NeZero m) (σ : G.Sheets m),
      ((G.lift σ).damage R r).card * (2:ℝ) / (G.lift σ).n < δ := by
  let C := G.bad_bound d R * (d+1:ℝ)^(r+1)*2
  have ht : Tendsto (fun n : ℕ => C/(G.n*n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop G.n_pos)
  obtain ⟨m,⟨hm,hk⟩,h⟩ := (((eventually_ge_atTop (2*(d+1)^R)).and
    (eventually_gt_atTop 0)).and (ht.eventually_lt_const hδ)).exists
  have : NeZero m := ⟨Nat.ne_of_gt hk⟩
  let B (σ : G.Sheets m) := (G.lift σ).badN R
  obtain ⟨σ,_,hs⟩ := exists_min_image univ B univ_nonempty
  have hh : B σ ≤ G.bad_bound d R := le_trans
    ((Dist.uniform (G.Sheets m)).const (B σ)).symm.le
    (((Dist.uniform (G.Sheets m)).mono (fun i => hs i (mem_univ i))).trans (mean_bad hd hm))
  refine ⟨m,inferInstance,σ,?_⟩
  rw [lift_n]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((damage_bound (lift_bounded σ hd) R r).trans
      (mul_le_mul_of_nonneg_right hh (by positivity))) (by norm_num))
      (mul_nonneg G.n_pos.le (Nat.cast_nonneg _))) h

end Graph

namespace Tree
variable {T S : Tree} {d r R : ℕ} {P : Paint} {Q : Palette} {δ c W : ℝ}

structure Copies {G : Graph} (M : Model G) (T : Tree) : Prop where
  vertex : ∀ i, ∃ v, M.b i = T.b v
  edge : ∀ e, ∃ v, ∃ i ∈ T.ports v, M.w e = T.w v i

theorem Copies.marks {G : Graph} {M : Model G} (h : Copies M T) (hW : T.Bounded W) :
    M.Marks W := by
  refine ⟨hW.1,fun i => ?_,fun e => ?_⟩
  · obtain ⟨v,hv⟩ := h.vertex i;exact hv.trans_le (hW.2.1 v)
  obtain ⟨v,i,_,hv⟩ := h.edge e;exact hv.trans_le (hW.2.2 _ _)

theorem Copies.exact {G : Graph} {M : Model G} (h : Copies M T) (hq : T.Exact Q)
    (h0 : Q.eval 0 = 0) : M.unroll.Exact Q := by
  constructor
  · intro x
    obtain ⟨v,hv⟩ := h.vertex x
    change Q.eval (M.b x) = M.b x
    rw [hv];exact hq.1 _
  intro x i
  change Q.eval (M.portWeight i) = M.portWeight i
  rcases M.portWeight_cases i with e|⟨z,e⟩
  · rw [e];exact h0
  obtain ⟨v,j,_,hj⟩ := h.edge z.1
  rw [e,hj];exact hq.2 _ _

def Within (S T : Tree) (P : Paint) (r : ℕ) (δ : ℝ) :=
  ∀ f : ℕ → ℝ, (∀ a, |f a| ≤ 1) → |S.test P r f - T.test P r f| < δ

open Graph in
/-- Finite approximants matching the rooted observations to arbitrary
accuracy. The entire graph may be required to have acyclic balls of
any prescribed radius R. -/
theorem sofic (hd : T.Cap d) (hc : 0 < c) (P : Paint) (r R : ℕ) (hδ : 0 < δ) :
    ∃ (G : Graph) (M : Model G), M.c = c ∧ Copies M T ∧ G.bounded d ∧ G.Clean R ∧
      M.unroll.Within T P (r+1) δ := by
  obtain ⟨I,fi,ni,v,h⟩ := sample P (r+1) hd (half_pos hδ)
  obtain ⟨e,he⟩ := h.pair hd.finite
  let H := Bipartite.network e
  let L := Bipartite.system e hc
  have hL : H.bounded d := fun x => (Bipartite.degree_eq e x).symm.trans_le (hd _)
  obtain ⟨m,nm,σ,hσ⟩ := clean_lift hL (r+1) R (half_pos hδ)
  let A := (H.lift σ).awayBad R
  let K := L.lifted σ
  refine ⟨_,K.retain A,rfl,?_,sub_bound (lift_bounded σ hL) A,clean_sub _ _,?_⟩
  · exact ⟨fun x => ⟨v x.1.1,rfl⟩,
      fun z => ⟨v z.val.1.1,z.val.1.2.val,z.val.1.2.property,rfl⟩⟩
  intro f hf
  have h₁ := (K.safe_test P f hf R (r+1)).trans_lt hσ
  have h₂ : |K.unroll.test P (r+1) f - T.test P (r+1) f| < δ/2 := by
    rw [show K.unroll.test P (r+1) f = L.unroll.test P (r+1) f from L.lift_same σ P _ _ hf]
    exact Bipartite.approximate he hc h f hf
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add h₁ h₂).trans_eq (add_halves δ))

end Tree
end
end Bethe
