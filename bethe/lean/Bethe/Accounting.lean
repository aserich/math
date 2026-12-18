module
public import Bethe.LocalValue

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Graph
open scoped Classical

namespace Graph
variable {G : Graph}

theorem block_sum (A : Finset G.E) (f : G.V → Finset G.V → ℝ) :
    (∑ i, f i (G.comp A i)) = ∑ C ∈ G.comps A, ∑ i ∈ C, f i C := by
  have ht (i : G.V) (_ : i ∈ univ) : G.comp A i ∈ G.comps A := comp_mem _ _
  rw [← sum_fiberwise_of_maps_to ht]
  apply sum_congr rfl
  intro C hC
  rw [fiber hC]
  exact sum_congr rfl fun _ hi => congrArg _ ((mem_block hC).mp hi)

theorem block_const (A : Finset G.E) (f : Finset G.V → ℝ) :
    (∑ i, f (G.comp A i)) = ∑ C ∈ G.comps A, (C.card:ℝ)*f C := by
  simp only [block_sum A (fun _ C => f C),sum_const,nsmul_eq_mul]

theorem internal_sum (A D : Finset G.E) (f : Finset G.V → ℝ) :
    (∑ e ∈ D, if G.conn A (G.left e) (G.right e) then f (G.comp A (G.left e)) else 0) =
    ∑ C ∈ G.comps A, ((G.inner C ∩ D).card:ℝ)*f C := by
  have ht (e : G.E) (_ : e ∈ D) : G.comp A (G.left e) ∈ G.comps A := comp_mem _ _
  rw [← sum_fiberwise_of_maps_to ht]
  apply sum_congr rfl
  intro C hC
  rw [← nsmul_eq_mul,← sum_const,← sum_filter]
  have he : ((D.filter fun e => G.comp A (G.left e) = C).filter
      (fun e => G.conn A (G.left e) (G.right e))) = G.inner C ∩ D := by
    ext e
    simp only [mem_filter,mem_inter,mem_inner,mem_block hC,← comp_eq_iff]
    grind
  rw [he]
  exact sum_congr rfl fun e h => congrArg _ ((mem_block hC).mp (mem_inner.mp (mem_inter.mp h).1).1)

theorem internal_open (A : Finset G.E) (f : Finset G.V → ℝ) :
    ∑ e ∈ A, f (G.comp A (G.left e)) =
      ∑ C ∈ G.comps A, ((G.inner C ∩ A).card:ℝ)*f C := by
  rw [← internal_sum]
  exact sum_congr rfl fun _ h => (ite_eq_left (conn.edge h)).symm

theorem internal_all (A : Finset G.E) (f : Finset G.V → ℝ) :
    (∑ e, if G.conn A (G.left e) (G.right e) then f (G.comp A (G.left e)) else 0) =
      ∑ C ∈ G.comps A, ((G.inner C).card:ℝ)*f C := by
  simpa only [inter_univ] using internal_sum A univ f

end Graph

namespace Model
variable {G : Graph} (M : Model G) {F H A B D : Finset G.E} {e f : G.E} {i : G.V}


def rootSpin (C : Finset G.V) := spin M.c (∑ i ∈ C, M.b i)
def blockH (C : Finset G.V) := h (M.rootSpin C)
def blockMinus (C : Finset G.V) := (1-M.rootSpin C)*log M.c
def blockField (C : Finset G.V) := (∑ i ∈ C, M.b i) * M.rootSpin C
def chargeH (C : Finset G.V) := ((C.card:ℝ) - (G.inner C).card)*M.blockH C

theorem emptyH (A : Finset G.E) : M.betheH ∅ A = ∑ C ∈ G.comps A, M.chargeH C := by
  unfold betheH plusMean
  simp only [belief_empty,observe_H,law_empty,sub_mul,one_mul,sum_sub_distrib]
  have he (i : G.V) : h (M.clr i A) = M.blockH (G.comp A i) := rfl
  simp only [he]
  rw [handshake,block_const A M.blockH,internal_all A M.blockH]
  simp only [chargeH,sub_mul,sum_sub_distrib]
  ring

theorem block_site (A : Finset G.E) :
    ∑ i, M.fieldTerm i (M.clr i A) = ∑ C ∈ G.comps A,
      (M.blockField C + C.card * M.blockMinus C) := by
  refine (block_sum A (fun i C => M.fieldTerm i (M.rootSpin C))).trans ?_
  apply sum_congr rfl
  intro C _
  unfold fieldTerm blockField blockMinus
  rw [sum_add_distrib,← Finset.sum_mul,sum_const,nsmul_eq_mul]

theorem block_open (A : Finset G.E) :
    ∑ e, M.openTerm e A = (∑ e ∈ A, log (M.w e)) -
      ∑ C ∈ G.comps A, ((G.inner C ∩ A).card:ℝ)*M.blockMinus C := by
  unfold openTerm
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_sub_distrib,← internal_open]
  rfl

def pins (A : Finset G.E) := ∑ e ∈ A, log (M.w e)
def blockValue (A : Finset G.E) (C : Finset G.V) :=
  M.chargeH C + M.blockField C + (C.card - ((G.inner C ∩ A).card:ℝ))*M.blockMinus C

theorem local_empty (A : Finset G.E) :
    M.localValue ∅ A = M.pins A + ∑ C ∈ G.comps A, M.blockValue A C := by
  rw [localValue,emptyH,law_empty,energy,block_site,block_open]
  simp only [blockValue,pins,sub_mul,sum_add_distrib,sum_sub_distrib]
  ring

end Model
end
end Bethe
