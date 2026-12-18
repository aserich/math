module
public import Bethe.Reindex

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

namespace Address

/-- An orientation-free identifier of the final dart. Re-rooting
moves its address but preserves this identifier, including on the
dummy words used to make the change of root invertible. -/
def suffix : Address → ℕ
  | [] => 0
  | a::[] => min a.1 a.2
  | _::b::t => suffix (b::t)

theorem jump_suffix (a : Letter) (w : Address) : suffix (jump a w) = suffix w := by
  cases w with
  | nil => rfl
  | cons b t =>
    by_cases h : b = a.swap
    · subst b
      cases t with
      | nil => rw [jump_back,suffix,suffix];exact min_comm _ _
      | cons d s =>
        rw [jump,ite_eq_left rfl]
        by_cases hd : d = a
        · subst d
          cases s <;> simp only [ite_true,suffix,Prod.fst_swap,Prod.snd_swap,min_comm]
        simp only [ite_eq_right hd,suffix]
    rw [jump_forward h,suffix]

end Address

namespace Graph
open Address
variable {G : Graph} {A B F : Finset G.E} {e f : G.E} {v u z : G.V}
  {S T : Finset G.V} {r s d g : ℕ}


def pairName (G : Graph) (a : G.Dart) : Letter := (number a,number (G.rev a))
@[simp] theorem pairName_rev (a : G.Dart) : G.pairName (G.rev a) = (G.pairName a).swap := by
  simp [pairName]

structure Chart (G : Graph) (F : Finset G.E) (v : G.V) where
  route : G.V → Address → Address
  root : route v = id
  end_id : ∀ u w, suffix (route u w) = suffix w
  step : ∀ a : G.Dart, a.1 ∈ F →
    route (G.dst a) = route (G.src a) ∘ jump (G.pairName a)

theorem Forest.charts (h : G.Forest S) (hF : F ⊆ G.inner S) (v : G.V) :
    Nonempty (G.Chart F v) := by
  induction F using Finset.induction_on generalizing v with
  | empty => exact ⟨⟨fun _ => id,rfl,fun _ _ => rfl,fun _ h => (notMem_empty _ h).elim⟩⟩
  | @insert e F he ih =>
    obtain ⟨heS,hFS⟩ := insert_subset_iff.mp hF
    obtain ⟨a,ha,hv⟩ : ∃ a : G.Dart, a.1 = e ∧ ¬G.conn F (G.dst a) v := by
      by_cases hl : G.conn F (G.left e) v
      · exact ⟨(e,true),rfl,fun hr => h.bridge hFS heS he (Or.inl ⟨rfl,rfl⟩) (hl.trans hr.symm)⟩
      exact ⟨(e,false),rfl,hl⟩
    subst e
    obtain ⟨C⟩ := ih hFS v
    obtain ⟨D⟩ := ih hFS (G.dst a)
    let L := C.route (G.src a) ∘ jump (G.pairName a)
    let p (u : G.V) := if G.conn F (G.dst a) u then L ∘ D.route u else C.route u
    have ep : p (G.dst a) = p (G.src a) ∘ jump (G.pairName a) := by
      have hh := h.bridge hFS heS he (G.dart_link a)
      simp only [p,ite_eq_left (conn.refl _),ite_eq_right (mt conn.symm hh),D.root,Function.comp_id]
      rfl
    refine ⟨⟨p,by simp only [p,ite_eq_right hv,C.root],?_,?_⟩⟩
    · intro u w
      dsimp only [p]
      split
      · simp only [L,Function.comp_apply,C.end_id,jump_suffix,D.end_id]
      exact C.end_id _ _
    intro b hb
    rcases mem_insert.mp hb with hb|hb
    · have hp : b = a ∨ b = G.rev a := by
        obtain ⟨x,i⟩ := a;obtain ⟨y,j⟩ := b
        change y = x at hb;subst y;cases i <;> cases j <;> simp [rev]
      rcases hp with rfl|rfl
      · exact ep
      rw [dst_rev,src_rev,pairName_rev,ep]
      funext t
      simp only [Function.comp_apply]
      symm;exact congrArg _ (by simpa only [Prod.swap_swap] using jump_cancel (G.pairName a).swap t)
    have hconn := (G.dart_link b).conn hb
    have hh : G.conn F (G.dst a) (G.dst b) ↔ G.conn F (G.dst a) (G.src b) :=
      ⟨fun hs => hs.trans hconn.symm,fun hs => hs.trans hconn⟩
    unfold p
    rw [if_congr hh rfl rfl,D.step b hb,C.step b hb]
    split <;> rfl
namespace Chart
variable (C : G.Chart F v)
def address (e : G.E) : Address := C.route (G.left e) [G.pairName (e,true)]

theorem suffix_address (e : G.E) :
    ∃ a : G.Dart, a.1 = e ∧ suffix (C.address e) = number a := by
  rw [address,C.end_id,suffix]
  rcases min_choice (G.pairName (e,true)).1 (G.pairName (e,true)).2 with h|h
  · exact ⟨(e,true),rfl,h⟩
  exact ⟨(e,false),rfl,h⟩

theorem injective : Function.Injective C.address := by
  intro e f h
  obtain ⟨a,rfl,ha⟩ := C.suffix_address e
  obtain ⟨b,rfl,hb⟩ := C.suffix_address f
  exact congrArg Prod.fst (number_inj (ha.symm.trans ((congrArg suffix h).trans hb)))

theorem address_dart (a : G.Dart) (ha : a.1 ∈ F) :
    C.route (G.src a) [G.pairName a] = C.address a.1 := by
  obtain ⟨e,_|_⟩ := a
  · have hh := C.step (e,true) ha
    rw [dst_left,src_left] at hh
    change C.route (G.right e) [G.pairName (G.rev (e,true))] = C.address e
    rw [hh,pairName_rev,Function.comp_apply,jump_back];rfl
  rfl

theorem preserve {A : Type} [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun z : Cloud A => z ∘ C.address) (iid ν) (Measure.pi (fun _ : G.E => ν)) := by
  refine ⟨Measurable.of_eval (fun i => measurable_pi_apply _),?_⟩
  rw [← Measure.infinitePi_eq_pi]
  exact Measure.map_infinitePi_infinitePi_of_inj C.injective

end Chart
end Graph
end
end Bethe
