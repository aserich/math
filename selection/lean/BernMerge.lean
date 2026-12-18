import Selection.GraphPairs
import BernHybrid
open Selection Real Finset Filter Topology
noncomputable section
namespace Sparse.Edges
variable {Q S : Type} [Fintype Q] [Fintype S] {n : ℕ} {a b C : ℝ}

def off (A : Q → Q → ℝ) (n : ℕ) : Rate (Config Q n) :=
  ∑ i : Pair n, (n:ℝ)⁻¹ • point (edge A i)

def loops (A : Q → Q → ℝ) (n : ℕ) : Rate (Config Q n) :=
  ∑ i : Fin n, ((n:ℝ)⁻¹/2) • point (fun z : Config Q n => A (z i) (z i))

omit [Fintype Q] in
theorem merge (A : Q → Q → ℝ) (h : ∀ i j, A i j = A j i) (n : ℕ) :
    graphRate (V:= Fin n) (table A) (1/2) = off A n + loops A n := by
  funext F
  let e : (Fin n × Fin n) ≃ (Fin 2 → Fin n) :=
    ⟨fun z i => if i = 0 then z.1 else z.2, fun z => (z 0,z 1),
      by intro z; simp, by intro z; funext i; fin_cases i <;> simp⟩
  let f := fun i j => F fun z : Config Q n => A (z i) (z j)
  have he : (∑ i : Fin 2 → Fin n, F fun z : Config Q n => table A (z ∘ i)) =
      ∑ i, ∑ j, f i j := by
    rw [← e.sum_comp,Fintype.sum_prod_type]
    simp [e,f,table]
  unfold graphRate
  rw [he,split_sum f (by intro i j; unfold f; congr 1; funext z; exact h _ _)]
  simp only [Fintype.card_fin,off,loops,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,point,← mul_sum,f]
  have hh : (n:ℝ)*(1/2)/(n:ℝ)^2 = (n:ℝ)⁻¹/2 := by
    by_cases hn : n = 0
    · simp [hn]
    field_simp
  rw [hh]
  unfold edge
  ring

theorem loop_cost (p : Selection.Dist S) {L K : Rate S} (hl : Valid L b) (hk : Valid K b)
    (hc : ∀ x ∈ Set.Icc (0:ℝ) b, |phi x| ≤ C) :
    |av (update p (L + K)) entropy - av (update p L) entropy| ≤ 2 * C * mass K := by
  rw [hl.tower hk p entropy_ct]
  have hct : Continuous (fun q => av (update q K) entropy) := (av_ct entropy_ct).comp hk.update_ct
  rw [← av_sub _ hct entropy_ct]
  apply av_bound _ (hct.sub entropy_ct)
  intro q
  change |av (update q K) entropy - entropy q| ≤ _
  rw [hk.cloud_entropy]
  have bound (i : S) := Supports.bound hk.supp hk.toRules (phi_ct.comp (continuous_apply i))
    (c:=C) (fun _ hv => hc _ (hv i))
  have hi : known q K ≤ C * mass K :=
    (q.mono (g:=fun _ => C * mass K) (fun i => le_of_abs_le (bound i))).trans_eq (q.const _)
  have hj : -(C*mass K) ≤ known q K :=
    (q.const _).symm.trans_le (q.mono (fun i => (abs_le.mp (bound i)).1))
  have hu := hk.cost_bound q (fun x hx => le_of_abs_le (hc x hx))
  rw [abs_le]
  constructor <;> linarith [hk.cost_nn q]
end Sparse.Edges
