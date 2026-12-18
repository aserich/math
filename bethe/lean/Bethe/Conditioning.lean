module
public import Bethe.DegreeFree
public import Bethe.LiftLimit

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Graph Filter Topology
open scoped Classical


namespace Model
variable {G : Graph} (M : Model G) {F H A B D : Finset G.E} {e f : G.E} {i : G.V}


/-- Observing all bits outside F and seeing precisely the open edges H. -/
def eventWeight (F H : Finset G.E) (u : Finset G.E → ℝ) :=
  ∑ A ∈ univ.filter (fun A => A \ F = H), G.weight M.c M.b M.w A * u A

theorem event_eq (hh : Disjoint F H) (u : Finset G.E → ℝ) :
    M.eventWeight F H u = (M.law F H).E u * M.part F H * ∏ e ∈ H, M.w e := by
  rw [law_E,Finset.sum_mul,eventWeight]
  symm
  have hx {A : Finset G.E} (ha : A ⊆ F) : (A ∪ H) ∩ F = A := by
    ext e; simp only [mem_inter,mem_union]
    have hb : e ∈ H → e ∉ F := fun h k => disjoint_left.mp hh k h
    exact ⟨fun h => h.1.resolve_right fun b => hb b h.2,fun h => ⟨Or.inl h,ha h⟩⟩
  apply sum_bij (fun A _ => A ∪ H)
  · intro A hA
    have ha := mem_powerset.mp hA
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    ext e;simp only [Finset.mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left fun j => h.2 (ha j),fun h =>
      ⟨Or.inr h,fun j => disjoint_left.mp hh j h⟩⟩
  · intro A hA B hB he
    exact (hx (mem_powerset.mp hA)).symm.trans
      ((congrArg (· ∩ F) he).trans (hx (mem_powerset.mp hB)))
  · intro A hA
    refine ⟨A ∩ F,mem_powerset.mpr inter_subset_right,?_⟩
    rw [← (mem_filter.mp hA).2];ext e;simp
  intro A hA
  rw [raw,weight,prod_union (Disjoint.mono_left (mem_powerset.mp hA) hh)]
  ring

theorem conditional_law (hh : Disjoint F H) (he : 0 < M.eventWeight F H (fun _ => 1))
    (u : Finset G.E → ℝ) :
    (M.law F H).E u = M.eventWeight F H u / M.eventWeight F H (fun _ => 1) := by
  rw [eq_div_iff he.ne',event_eq _ hh,event_eq _ hh,Dist.const,one_mul,mul_assoc]

end Model

namespace Step

variable {G : Graph} (S : Step G) (M : Model G)

def bit (A : Finset G.E) := if S.e ∈ A then (1:ℝ) else 0

/-- Covariance with the revealed bit. For a colored variable the argument
is its conditional expectation given the open set. -/
def cov (f : Finset G.E → ℝ) :=
  (M.law S.before S.H).E (fun A => S.bit A * f A) -
    (M.law S.before S.H).E S.bit * (M.law S.before S.H).E f

theorem bit_prod (f : Finset G.E → ℝ) :
    (M.law S.before S.H).E (fun A => S.bit A * f A) =
      S.p M * (M.law S.F S.after).E f := by
  have h0 : (M.law S.F S.H).E (fun A => S.bit A * f A) = (M.law S.F S.H).E (fun _ => 0) := by
    apply M.law_eq
    intro A hA
    simp [bit,S.unpinned,show S.e ∉ A from fun he => S.fresh (hA he)]
  have h1 : (M.law S.F S.after).E (fun A => S.bit A * f A) = (M.law S.F S.after).E f := by
    apply M.law_eq
    intro A _
    simp [bit,after]
  rw [split,h0,h1,Dist.const,avg,mul_zero,zero_add]

theorem cov_eq (f : Finset G.E → ℝ) :
    S.cov M f = S.p M * (1-S.p M) * S.jump (fun F H => (M.law F H).E f) := by
  have he : (M.law S.before S.H).E S.bit = S.p M := by simpa using S.bit_prod M (fun _ => 1)
  rw [cov,bit_prod,he,S.split,avg,jump]
  ring

/-- Lemma 7 for every realizable conditioning, in covariance form. -/
theorem separator_cov {η : ℝ} {R : ℕ} (hη : 0 < η) (hη' : η ≤ 1) (hb : M.AtLeast η)
    (hr : 0 < R) {i : G.V} (h : i ∉ G.ball (G.left S.e) (R+1)) :
    0 ≤ S.cov M (M.clr i) ∧ S.cov M (M.clr i) ≤ 2*Model.coeff M.c/(η*R)*S.cov M M.total := by
  have hn := mul_nonneg (S.prob M).1 (sub_nonneg.mpr (S.prob M).2)
  rw [cov_eq,cov_eq]
  refine ⟨mul_nonneg hn (S.site_nn M i),?_⟩
  change _ * S.siteJump M i ≤ _ * (_ * S.totalJump M)
  have hd := S.separated M hη hη' hb h
  rw [mul_left_comm _ (S.p M * _),show 2*Model.coeff M.c/(η*R) = (2*Model.coeff M.c/η) / R by ring,div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mpr (by rw [mul_comm];exact hd)) hn

end Step
end
end Bethe
