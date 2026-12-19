module

public import Capacity.Cut

/-! Exact additivity for independent uses. Subadditivity for arbitrary
encoders follows from the same calculation with entropy subadditivity. -/
@[expose] public section
namespace Capacity
open Finset
noncomputable section

namespace FD
variable {A B I : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype B]

theorem ent_joint (p : FD (I → A)) :
    p.ent ≤ ∑ i,(p.map (fun v ↦ v i)).ent := by
  let q := fun i ↦ p.map (fun v ↦ v i)
  have h (v : I → A) (hv : 0 < p v) : 0 < pi q v :=
    prod_pos fun i _ ↦ p.map_pos (fun w ↦ w i) v hv
  refine (p.ent_gibbs _ h).trans_eq ?_
  have he : p.E (fun v ↦ lb (pi q v)) = p.E (fun v ↦ ∑ i, lb (q i (v i))) := by
    apply agree_pos
    intro v hv
    have hh := h v hv
    rw [pi_apply] at hh ⊢
    simp only [lb,Real.log_prod (prod_ne_zero_iff.mp hh.ne'),sum_div]
  rw [he,FD.sum]
  simp only [ent,map_E,sum_neg_distrib,q]

theorem pay_pi (p : I → FD A) (k : I → A → FD B) :
    (pi p).pay (fun u ↦ pi fun i ↦ k i (u i)) = ∑ i,(p i).pay (k i) := by
  rw [pay,pi_bind,ent_pi]
  simp only [pay,ent_pi,FD.sum,sum_sub_distrib]
  exact congrArg (_ - ·) (Fintype.sum_congr _ _ fun i ↦
    pi_E_coord p i (fun x ↦ (k i x).ent))

theorem pay_many (p : FD A) (k : I → A → FD B) :
    p.pay (fun u ↦ pi fun i ↦ k i u) ≤ ∑ i,p.pay (k i) := by
  let q := p.bind (fun u ↦ pi fun i ↦ k i u)
  have he (i : I) : q.map (fun v ↦ v i) = p.bind (k i) := by
    apply ext_E
    intro f
    simp only [q,map_E,bind_E,pi_E_coord]
  have h := ent_joint q
  simp_rw [he] at h
  simp only [pay,ent_pi,FD.sum,sum_sub_distrib]
  exact sub_le_sub_right h _

end FD

namespace MAC

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  {X : ι → Type} [∀ i,Fintype (X i)]

abbrev Track (X : ι → Type) (J : Type) (i : ι) := J → X i
def frame (u : Input (Track X J)) (j : J) : Input X := fun i ↦ u i j
def independent (p : J → Product X) : Product (Track X J) :=
  fun i ↦ FD.pi (fun j ↦ p j i)
def block (W : Ch (Input X)) (J : Type) [Fintype J] [DecidableEq J] :
    Ch (Input (Track X J)) :=
  Ch.table fun u ↦ FD.pi (fun j ↦ W.law (frame u j))

theorem transpose (p : J → Product X) :
    (FD.pi (independent p)).map frame = FD.pi fun j ↦ FD.pi (p j) := by
  ext y
  let e : Input (Track X J) ≃ (J → Input X) :=
    ⟨frame,fun u i j ↦ u j i,fun _ ↦ rfl,fun _ ↦ rfl⟩
  let x := e.symm y
  have he : frame x = y := e.apply_symm_apply _
  rw [← he,FD.map_apply_inj _ frame e.injective x]
  simp only [independent,FD.pi_apply,frame]
  exact prod_comm

omit [Fintype ι] [∀ i,Fintype (X i)] [Fintype J] [DecidableEq J] in
theorem frame_replace (S : Finset ι) (u v : Input (Track X J)) (j : J) :
    frame (replace S u v) j = replace S (frame u j) (frame v j) := by
  funext i
  by_cases h : i ∈ S <;> simp [replace,frame,h]

theorem cut_time (W : Ch (Input X)) (p : Product (Track X J)) (S : Finset ι) :
    cut (block W J) p S =
    (FD.pi p).E fun u ↦ (FD.pi p).pay (fun v ↦ FD.pi (fun j ↦
      W.law (replace S (frame u j) (frame v j)))) := by
  rw [cut_formula]
  simp only [block,Ch.table,frame_replace]
  rfl

theorem cut_block (W : Ch (Input X)) (p : J → Product X) (S : Finset ι) :
    cut (block W J) (independent p) S = ∑ j,cut W (p j) S := by
  let y (u v : Input X) := W.law (replace S u v)
  have he (u : Input (Track X J)) :
      (FD.pi (independent p)).pay (fun v ↦ FD.pi (fun j ↦ y (frame u j) (frame v j))) =
      ∑ j,(FD.pi (p j)).pay (y (frame u j)) := by
    let k (v : J → Input X) := FD.pi fun j ↦ y (frame u j) (v j)
    have ht := FD.pay_map (FD.pi (independent p)) frame k
    rw [transpose] at ht
    exact ht.trans (FD.pay_pi (fun j ↦ FD.pi (p j)) (fun j ↦ y (frame u j)))
  rw [cut_time]
  refine (FD.agree (FD.pi (independent p)) he).trans ?_
  rw [FD.sum]
  refine Fintype.sum_congr _ _ fun j ↦ ?_
  let f (z : J → Input X) := (FD.pi (p j)).pay (y (z j))
  refine (FD.map_E (FD.pi (independent p)) frame f).symm.trans ?_
  rw [transpose,cut_formula]
  exact FD.pi_E_coord (fun t ↦ FD.pi (p t)) j (fun u ↦ (FD.pi (p j)).pay (y u))

theorem cut_many (W : Ch (Input X)) (p : Product (Track X J)) (S : Finset ι) :
    cut (block W J) p S ≤ ∑ j,cut W (fun i ↦ (p i).map (fun v ↦ v j)) S := by
  rw [cut_time]
  refine (FD.mono (FD.pi p) (fun u ↦ FD.pay_many (FD.pi p) (fun j v ↦
    W.law (replace S (frame u j) (frame v j))))).trans_eq ?_
  rw [FD.sum]
  refine Fintype.sum_congr _ _ fun j ↦ ?_
  refine Eq.trans ?_ (cut_map W S p (fun _ v ↦ v j))
  rw [cut_formula]
  change _ = (FD.pi p).E fun u ↦ (FD.pi p).pay fun v ↦ W.law (frame (replace S u v) j)
  simp only [frame_replace]

end MAC
end
end Capacity
