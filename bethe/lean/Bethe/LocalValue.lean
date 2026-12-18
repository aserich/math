module
public import Bethe.OpenBit
public import Bethe.Beliefs

@[expose] public section
namespace Bethe.Model
noncomputable section
open Finset Real Graph
open scoped Classical

variable {G : Graph} (M : Model G) {F H A B D : Finset G.E} {e f : G.E} {i : G.V}

def fieldTerm (i : G.V) (x : ℝ) := M.b i * x + (1-x)*log M.c
def openTerm (e : G.E) (A : Finset G.E) :=
  if e ∈ A then log (M.w e) - (1-M.clr (G.left e) A)*log M.c else 0
def energy (A : Finset G.E) := (∑ i, M.fieldTerm i (M.clr i A)) + ∑ e, M.openTerm e A

def localValue (F H : Finset G.E) := M.betheH F H + (M.law F H).E M.energy

def normSum := ∑ e, log (1+M.w e)
def pressure := G.P M.c M.b M.w
def bethe := G.Bval M.c M.b M.w
def actual := (M.localValue univ ∅ - M.normSum) / G.n

theorem observed_energy (e : G.E) (A : Finset G.E) :
    (M.observe e A).E (energyBit M.c (M.w e)) = M.openTerm e A := by
  have ha (z : Obs) (hz : 0 < M.observe e A z) : z.2 = decide (e ∈ A) := by
    obtain ⟨i,_,rfl⟩ := (M.pair e A).image_support (f:=fun i => (i,decide (e ∈ A))) hz
    rfl
  by_cases he : e ∈ A
  · have hh (z : Obs) (hz : 0 < M.observe e A z) : energyBit M.c (M.w e) z =
        log (M.w e) - (1-up (Obs.first z))*log M.c := by
      simp [energyBit,ha z hz,he,Obs.first]
    rw [Dist.support_eq _ hh,Dist.sub,Dist.const,Dist.right,Dist.sub,Dist.const,openTerm,ite_eq_left he]
    rw [← Dist.yes,M.first_yes]
  have hh (z : Obs) (hz : 0 < M.observe e A z) : energyBit M.c (M.w e) z = 0 := by
    simp [energyBit,ha z hz,he]
  rw [Dist.support_eq _ hh,Dist.const,openTerm,ite_eq_right he]

theorem belief_energy (e : G.E) (F H : Finset G.E) :
    (M.belief e F H).E (energyBit M.c (M.w e)) = (M.law F H).E (M.openTerm e) := by
  simp only [belief,Dist.bind_E,observed_energy]

theorem field_energy (i : G.V) (F H : Finset G.E) :
    (M.law F H).E (fun A => M.fieldTerm i (M.clr i A)) = M.fieldTerm i (M.plusMean i F H) := by
  rw [fieldTerm,plusMean]
  simp only [fieldTerm,Dist.add,Dist.left,Dist.right,Dist.sub,Dist.const]

theorem positive_open (h : 0 < M.law univ ∅ A) (he : e ∈ A) : 0 < M.w e := by
  rcases (show 0 ≤ M.w e from M.hw e).eq_or_lt with h0|h0
  · rw [law_free] at h
    have hp : ∏ i ∈ A, M.w i = 0 := prod_eq_zero he h0.symm
    simp [fk,trunc,weight,hp] at h
  exact h0

theorem actual_support (e : G.E) : Compatible (M.w e) (M.belief e univ ∅) := by
  intro z hz hb
  obtain ⟨A,hA,hz'⟩ := (M.law univ ∅).support_find (f:=fun A => M.observe e A z) hz
  obtain ⟨i,hi,he⟩ := (M.pair e A).image_support (f:=fun i => (i,decide (e ∈ A))) hz'
  subst z
  have hmem : e ∈ A := of_decide_eq_true hb
  refine ⟨?_,M.positive_open hA hmem⟩
  have h := conn.edge (G:=G) hmem
  simp only [pair,ite_eq_left h] at hi
  obtain ⟨a,_,rfl⟩ := (coin _ ((M.clr_allowed (G.left e) A).unit M.hc)).image_support
    (f:=fun i => (i,i)) hi
  rfl

/-- The literal colored objective, written as in the binary variational problem. -/
def actualEdge (e : G.E) := (M.belief e univ ∅).H - h (M.plusMean (G.left e) univ ∅) -
  h (M.plusMean (G.right e) univ ∅) + (M.belief e univ ∅).E (energyBit M.c (M.w e)) -
    log (1+M.w e)

def sites (i : G.V) := M.plusMean i univ ∅

theorem sites_trial : Trial (G:=G) M.c M.sites := fun _ => M.plus_allowed _ _ _

theorem actual_expression : M.actual =
    (G.bulk M.c M.b M.sites + ∑ e, M.actualEdge e) / G.n := by
  unfold actual localValue normSum betheH actualEdge bulk sites
  unfold energy
  rw [Dist.add,Dist.sum,Dist.sum]
  simp only [field_energy,belief_energy,sub_mul,one_mul,sum_sub_distrib,sum_add_distrib]
  rw [handshake,sum_add_distrib (f:=fun e => h (M.plusMean (G.left e) univ ∅))]
  have he (i : G.V) : site M.c (M.b i) (M.plusMean i univ ∅) =
      h (M.plusMean i univ ∅) + M.fieldTerm i (M.plusMean i univ ∅) := by
    unfold site fieldTerm;ring
  simp only [he,sum_add_distrib];ring

theorem actual_le : M.actual ≤ M.bethe := by
  rw [M.actual_expression]
  refine le_trans ?_ (le_B M.hc M.hb M.hw M.sites_trial)
  apply div_le_div_of_nonneg_right _ G.n_pos.le
  apply add_le_add le_rfl
  apply sum_le_sum
  intro e _
  have hh := opening M.hc (M.hw e) (M.actual_support e)
  rw [left_belief,right_belief] at hh
  exact hh

theorem local_drop (S : Step G) : S.drop M M.localValue = S.drop M M.betheH := by
  unfold localValue
  rw [Step.drop_add,Step.drop_E,add_zero]

end
end Bethe.Model
