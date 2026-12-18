module
public import Extremes.Charge
public import Extremes.Affinity

@[expose] public section
namespace Selection.Extremes
open Real MeasureTheory Finset Filter Topology
noncomputable section

variable {k : ℕ} {a b θ t : ℝ} {μ ν : Trial Bool}


variable {S : Finset (Fin k)} {B : Finset (Finset (Fin k))} {j : Fin k}
  {F : (Bool → ℝ) → ℝ}

def Covers (B : Finset (Finset (Fin k))) := ∀ j, ∃ S ∈ B, j ∈ S

def oneMessage (θ : ℝ) (S : Finset (Fin k)) (j : Fin k) (u : Fin k → Dist Bool) (c : Bool) :=
  1 + θ * (spin c * ∏ i ∈ S.erase j, mag (u i))

def other (θ : ℝ) (B : Finset (Finset (Fin k))) (u : Fin k → Dist Bool) :=
  ∏ T ∈ B, check θ (fun _ => mag) T u

structure Gauge (F : (Bool → ℝ) → ℝ) : Prop where
  ct : Continuous F
  scale : ∀ a : ℝ, 0 ≤ a → ∀ v, F (fun i => v i * a) = F v * a

theorem oneMessage_ct (θ : ℝ) (S : Finset (Fin k)) (j : Fin k) :
    Continuous (oneMessage θ S j) := by
  apply continuous_pi
  intro c
  exact continuous_const.add (continuous_const.mul
    (continuous_const.mul (many_ct (u:=fun _ => mag) (fun _ => mag_ct) _)))

theorem oneMessage_reads (F : (Bool → ℝ) → ℝ) (θ : ℝ) (S : Finset (Fin k)) (j : Fin k) :
    Reads S fun u => F (oneMessage θ S j u) := by
  intro u v e
  apply congrArg F
  funext c
  unfold oneMessage
  rw [prod_congr (s₂ := S.erase j) (g := fun i => mag (v i)) rfl
    (fun i hi => congrArg mag (e i (mem_of_mem_erase hi)))]

theorem other_nn (h : θ ∈ Set.Ico (0:ℝ) 1) (u : Fin k → Dist Bool) : 0 ≤ other θ B u :=
  prod_nonneg fun S _ => (sub_nonneg.mpr h.2.le).trans
    (check_range h.1 (w:=fun _ => mag) (fun _ => mag_abs) S u).1

theorem at_slot (d : System B) (hs : S ∈ B) (hj : j ∈ S)
    (θ : ℝ) (u : Fin k → Dist Bool) (c : Bool) :
    slice (interactionRate θ B) u j c = oneMessage θ S j u c * other θ (B.erase S) u := by
  rw [table_slice d.disjoint,← mul_prod_erase _ _ hs]
  apply congrArg₂ (· * ·)
  · unfold check oneMessage
    rw [← mul_prod_erase _ _ hj]
    simp only
    congr 3
    apply prod_congr rfl
    intro i hi
    rw [ite_eq_right (mem_erase.mp hi).1]
  · unfold other
    refine prod_congr rfl fun T ht => congrArg (fun z => 1+θ*z) <| prod_congr rfl fun i hi => ?_
    have a := mem_erase.mp ht
    have e : i ≠ j := by
      intro he
      subst j
      exact disjoint_left.mp (d.disjoint T a.2 S hs a.1) hi hj
    exact ite_eq_right e

theorem slot_eval (d : System B) (hs : S ∈ B) (hj : j ∈ S)
    (h : θ ∈ Set.Ico (0:ℝ) 1) (hf : Gauge F) (e : Bary prior μ) :
    slot (interactionRate θ B) μ j F =
    batch (av μ) k fun u => F (oneMessage θ S j u) := by
  let G := fun u => F (oneMessage θ S j u)
  have hc : Continuous G := hf.ct.comp (oneMessage_ct _ _ _)
  have a : Apart (B.erase S) := fun _ h _ g => d.disjoint _ (mem_of_mem_erase h) _ (mem_of_mem_erase g)
  have hd : Disjoint S ((B.erase S).biUnion id) :=
    Apart.rest (by rw [insert_erase hs];exact d.disjoint) (notMem_erase _ _)
  have h1 := fun T (_ : T ∈ B.erase S) =>
    check_ct θ (w:=fun _ => mag) (fun _ => mag_ct) T
  have h2 := fun T (_ : T ∈ B.erase S) =>
    check_reads θ (k:=k) (fun _ => mag) T
  change batch (av μ) k (fun u => F (slice (interactionRate θ B) u j)) = _
  have eq (u : Fin k → Dist Bool) :
      F (slice (interactionRate θ B) u j) = G u * other θ (B.erase S) u := by
    rw [funext (at_slot d hs hj θ u),hf.scale _ (other_nn h u)]
  simp only [eq,other]
  rw [← tensor_same,separated (fun _ => av_mean μ) hd hc (groups_ct h1)
    (oneMessage_reads F θ S j) (groups_reads h2),groups_mean (fun _ => av_mean μ) a h1 h2]
  have m (T) (ht : T ∈ B.erase S) :=
    check_unit (D:=fun _ => av μ) (w:=fun _ => mag) (fun _ => av_mean μ) (fun _ => mag_ct)
      (fun _ => mag_bary e) (d.has T (mem_of_mem_erase ht)) θ
  rw [prod_eq_one m,mul_one]

end
end Selection.Extremes
