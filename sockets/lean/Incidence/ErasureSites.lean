module
public import Incidence.ErasureEdge

@[expose] public section
open Sockets Selection OnePool Finset Filter Real Topology
noncomputable section
namespace Codes.BEC
open Codes.Density Codes.Density.Xor
variable {k d m : ℕ} {u : ℝ} {x : Fin k → ℝ}

variable (v : Fin k → Fin d) (w : Fin k → Fin m) {p : Fin d → ℝ}

def response (x : Fin k → ℝ) (i : Fin k) := 1 - success ((atCheck w (w i)).erase i) x
def variableSet (a : Fin d) := univ.filter (fun i => a = v i)
def update (p : Fin d → ℝ) (x : Fin k → ℝ) (i : Fin k) :=
  p (v i) * ∏ j ∈ (variableSet v (v i)).erase i, response w x j

def site (p : Fin d → ℝ) (x : Fin k → ℝ) (a : Fin d) :=
  p a * ∏ j ∈ variableSet v a, response w x j
def value (p : Fin d → ℝ) (x : Fin k → ℝ) :=
  (∑ a, site v w p x a) - ∑ r, multiple (atCheck w r) x

theorem cube_iff (z : Fin k → ℝ) : z ∈ Cube k ↔ ∀ i, z i ∈ Pr :=
  ⟨fun h i => ⟨h.1 i,h.2 i⟩,fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩⟩

theorem response_mem (hx : x ∈ Cube k) : response w x ∈ Cube k := by
  rw [cube_iff]
  intro i
  have he := success_mem ((atCheck w (w i)).erase i) hx
  exact ⟨sub_nonneg.mpr he.2,sub_le_self _ he.1⟩

theorem update_mem (hp : p ∈ Cube d) (hx : x ∈ Cube k) : update v w p x ∈ Cube k := by
  have hy := response_mem w hx
  rw [cube_iff]
  exact fun i => ⟨mul_nonneg (hp.1 _) (prod_nonneg fun j _ => hy.1 j),
    (mul_le_of_le_one_left (prod_nonneg fun j _ => hy.1 j) (hp.2 _)).trans
      (prod_le_one₀ (fun j _ => hy.1 j) (fun j _ => hy.2 j))⟩

theorem identity_route (i : Fin k) : routes id i = Selection.atom i := by
  apply Selection.Dist.ext
  intro j
  rw [routes_at,atom_apply]
  have he : lane id i = {i} := by ext; simp [lane]
  simp [he,eq_comm]

def broadcast (w : Fin k → Fin m) (μ : Fin k → Belief) (i : Fin k) :=
  message (hard (atCheck w (w i))) μ i

theorem outputs (μ : Fin k → Belief) : MET.received w id μ = broadcast w μ := by
  funext i f
  simp only [MET.received,pick,identity_route,Selection.Dist.atom_E]
  unfold broadcast
  rw [message_soft (check_mem.mpr rfl)]
  rfl

theorem broadcast_chan (μ : Fin k → Belief) (i) :
    Chan (broadcast w μ i) 2 := message_chan (hard_block _).toChan _ _

theorem read (hx : x ∈ Cube k) (s : Finset (Fin k)) :
    ∃ r : Pr, r.val = ∏ j ∈ s, response w x j ∧
       out fair (stack (fun i => if i ∈ s then broadcast w (profile hx) i else skipObs)) =
         becLaw r := by
  let D := fun i => if i ∈ s then broadcast w (profile hx) i else skipObs
  let y := pack (response_mem w hx)
  let r := fun i => if i ∈ s then y i else (1:Pr)
  have hc (i) : Chan (D i) 2 := by
    unfold D
    split
    · exact broadcast_chan w _ i
    exact skip_chan (by norm_num)
  have he (i) : out fair (D i) = becLaw (r i) := by
    unfold D r
    split
    · exact incoming_law _ (check_mem.mpr rfl) hx rfl
    exact bec_skip
  refine ⟨_,?_,bec_stack (by norm_num) hc he⟩
  have h : ∀ t : Finset (Fin k), (∏ i ∈ t, r i).val = ∏ i ∈ t, (r i).val := by
    intro t
    induction t using Finset.induction_on with
    | empty => rw [prod_empty,prod_empty];rfl
    | @insert i t hi ih =>
      rw [prod_insert hi,prod_insert hi,← ih];rfl
  rw [h,← prod_ite_mem_eq s (fun j => response w x j)]
  apply prod_congr rfl
  intro i _
  unfold r
  split <;> rfl


def signals (hp : p ∈ Cube d) := Affine.channel (pack hp)
theorem site_bits (hp : p ∈ Cube d) (hx : x ∈ Cube k) (a : Fin d) :
    MET.g v w id (signals hp) (profile hx) a = site v w p x a := by
  obtain ⟨r,hr,he⟩ := read w hx (variableSet v a)
  have heq : keepFor v (broadcast w (profile hx)) a =
      fun i => if i ∈ variableSet v a then broadcast w (profile hx) i else skipObs :=
    funext fun _ => by simp [keepFor,variableSet]
  have hl := local_block (Erasure.bec (pack hp a).property)
  have hu := keep_chan v (by norm_num : (1:ℝ) ≤ 2) (broadcast_chan w (profile hx)) a
  rw [← heq] at he
  have ha := bec_product hl.toChan (stack_chan (by norm_num) hu)
    (u:=pack hp a) rfl he
  rw [MET.g,outputs,remaining,signals,Affine.channel,ha,bec_entropy,
    site,← hr,div_eq_iff (by positivity)]
  change log 2 * (p a * r.val) = _
  ring

theorem at_edge (μ : Fin k → Belief) (L : Fin d → Rate Bool) (i : Fin k) :
    MET.DE v w id L μ i = hole fair (L (v i))
      (keepFor v (broadcast w μ) (v i)) i := by
  apply av_ext
  intro f hf
  rw [MET.DE,lawSum_av _ _ _ hf,identity_route,Selection.Dist.atom_E,outputs]

theorem de_bec (hp : p ∈ Cube d) (hx : x ∈ Cube k) :
    MET.DE v w id (signals hp) (profile hx) = profile (update_mem v w hp hx) := by
  funext i
  obtain ⟨r,hr,he⟩ := read w hx ((variableSet v (v i)).erase i)
  have heq : omitAt (keepFor v (broadcast w (profile hx)) (v i)) i =
      fun j => if j ∈ (variableSet v (v i)).erase i then broadcast w (profile hx) j else skipObs := by
    funext j
    by_cases hj : j = i
    · simp [hj,omitAt]
    simp [keepFor,omitAt,hj,variableSet]
  rw [← heq] at he
  have hu := keep_chan v (by norm_num : (1:ℝ) ≤ 2) (broadcast_chan w (profile hx)) (v i)
  have hl := local_block (Erasure.bec (pack hp (v i)).property)
  rw [at_edge,hole]
  refine Eq.trans (bec_product hl.toChan (stack_chan (by norm_num)
    (omit_chan (by norm_num) hu i)) (u:=pack hp (v i)) rfl he) ?_
  apply congrArg becLaw
  apply Subtype.ext
  change p (v i)*r.val = _
  rw [hr]
  rfl

theorem bits (hp : p ∈ Cube d) (hx : x ∈ Cube k) :
    MET.potential v w id (signals hp) (profile hx) = value v w p x / d := by
  simp only [MET.potential,site_bits,checkLoss_eq,value]
end Codes.BEC
