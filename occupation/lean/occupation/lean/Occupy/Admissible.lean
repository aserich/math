module
public import Occupy.Attempts

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {n d m k l h L M j : ℕ}
variable {T U V : Pattern n d m k} {a b : Edge n d m k}
variable {X : Rep n d m k l} {D : Rep n d m k h}
variable {C : Type} [Fintype C] [DecidableEq C] {w : C → ℕ}
variable {e : Ports n d ≃ Ports m k}
variable (p : Paint n d m k w)

open scoped Classical
variable [NeZero l]
namespace Paint

omit [Fintype C] in
theorem base_trial (H : X.Sane) :
    baseProb p.f X.edges = p.trial X := by
  let W := fun i => (m*(w (p.palette X i):ℝ))⁻¹
  have he (i) : (pop p.f (p.f (X.out i).1):ℝ)⁻¹ = W i := by
    rw [p.f_pop,Nat.cast_mul]
    rfl
  have hg (i) : (pop p.f (p.f (X.back i).1):ℝ)⁻¹ = W (i+1) := by
    rw [p.f_pop,Nat.cast_mul]
    rfl
  rw [baseProb,Rep.edges,prod_image H.inj.injOn,Fintype.prod_prod_type]
  simp only [Fintype.prod_bool,Rep.edge_out,Rep.edge_back,he,hg,prod_mul_distrib]
  have hw : (∏ i, W (i+1)) = ∏ i, W i := Equiv.prod_comp (Equiv.addRight (1:ZMod l)) W
  rw [hw,← sq,← prod_pow]
  simp only [trial,cost,W, inv_pow]

omit [Fintype C] in
theorem try_iff (X : Rep n d m k l) :
    X ∈ p.tries l ↔ (∀ i, X.x i ≠ X.y i) ∧ (∀ i, X.z i ≠ X.w i) ∧ agrees X.edges p.f p.g := by
  rw [tries,mem_filter,and_iff_right (mem_univ _),localList,Fintype.mem_piFinset]
  constructor
  · intro h
    have hg i := (mem_filter.mp (h i)).2
    refine ⟨fun i => (hg i).2.1,fun i => (hg i).2.2.2.2,?_⟩
    intro q hq
    obtain ⟨i,rfl|rfl⟩ := Rep.mem_edges.mp hq
    · exact (hg i).2.2.1
    · exact (hg i).2.2.2.1
  · rintro ⟨h,g,ha⟩ i
    exact mem_filter.mpr ⟨mem_univ _,rfl,h i,ha _ (X.out_mem i),ha _ (X.back_mem i),g i⟩

end Paint

def Fresh (T : Pattern n d m k) (X : Rep n d m k l) :=
  Function.Injective X.v ∧ Function.Injective X.u ∧
  (∀ i, X.v i ∉ variablesOf T) ∧ ∀ i, X.u i ∉ factorsOf T

theorem fresh_iff (T : Pattern n d m k) (X : Rep n d m k l) :
    Fresh T X ↔ Function.Injective X.v ∧ Function.Injective X.u ∧ apart T X.edges := by
  unfold Fresh
  refine and_congr_right (fun _ => and_congr_right (fun _ => ?_))
  constructor
  · rintro ⟨a,b⟩ p hp q hq
    have hv (i) : p.1.1 ≠ X.v i := fun h => a i (h ▸ at_variable hp)
    have hu (i) : p.2.1 ≠ X.u i := fun h => b i (h ▸ at_factor hp)
    obtain ⟨i,rfl|rfl⟩ := Rep.mem_edges.mp hq
    · exact ⟨hv _,hu _⟩
    · exact ⟨hv _,hu _⟩
  · intro h
    constructor
    · intro i hi
      obtain ⟨p,hp,e⟩ := mem_image.mp hi
      exact (h p hp _ (X.out_mem i)).1 e
    · intro i hi
      obtain ⟨p,hp,e⟩ := mem_image.mp hi
      exact (h p hp _ (X.out_mem i)).2 e

namespace Paint
def cycleMass (T : Pattern n d m k) (l : ℕ) :=
  ∑ R : Pattern n d m k with Circuit R l ∧ apart T R ∧ agrees R p.f p.g, baseProb p.f R

omit [Fintype C] in
theorem cycleMass_eq (T : Pattern n d m k) (l : ℕ) [NeZero l] :
    (2*l:ℝ) * p.cycleMass T l =
      ∑ X ∈ p.tries l with Fresh T X, p.trial X := by
  let Q := fun R => apart T R ∧ agrees R p.f p.g
  have he : (p.tries l).filter (Fresh T) =
      (reps n d m k l).filter (fun X => Q X.edges) := by
    ext X
    rw [mem_filter,mem_filter,p.try_iff,in_reps,fresh_iff]
    exact ⟨fun ⟨⟨a,b,c⟩,d,e,f⟩ => ⟨⟨d,e,a,b⟩,f,c⟩,
      fun ⟨h,g,p⟩ => ⟨⟨h.hv,h.hu,p⟩,h.iv,h.iu,g⟩⟩
  rw [he]
  have hg := orient_sum (l:=l) (fun R : Pattern n d m k => if Q R then baseProb p.f R else 0)
  rw [← sum_filter,← sum_filter,filter_filter] at hg
  rw [cycleMass,← hg]
  exact sum_congr rfl fun X hX => p.base_trial (in_reps.mp (mem_filter.mp hX).1)
end Paint
end
end Occupy
