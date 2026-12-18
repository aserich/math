module
public import Optimizers.Stable

@[expose] public section
namespace Selection.Optimizers
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L K : Rate Q} {μ ν : Trial Q} {v : Q → ℝ}
variable {N m : ℕ} {h δ s ε T z r opt : ℝ} {Ψ : Statistic Q}
variable {J : Type} [Fintype J] {V : J → Q → ℝ}

variable [Nonempty Q] {θ : ℝ}

def weight (v : Q → ℝ) := ∑ i, exp (v i)

theorem weight_pos (v : Q → ℝ) : 0 < weight v :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

def soft (v : Q → ℝ) : Dist Q :=
  ⟨fun i => exp (v i) / weight v,fun i => div_nonneg (exp_pos _).le (weight_pos v).le,by
    rw [← sum_div]
    exact div_self (weight_pos v).ne'⟩

theorem soft_ct (Q : Type) [Fintype Q] [Nonempty Q] :
    Continuous (soft (Q:=Q)) := by
  have hw : Continuous (weight (Q:=Q)) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).rexp
  exact (continuous_pi fun i =>
    (continuous_apply i).rexp.div hw (fun v => (weight_pos v).ne')).subtype_mk _

theorem soft_log (p : Dist Q) (hp : ∀ i, 0 < p i) :
    soft (fun i => log (p i)) = p := by
  have h : weight (fun i => log (p i)) = 1 := by
    simp only [weight,exp_log (hp _)]
    exact p.2.2
  exact Dist.ext fun i => by
    change exp (log (p i)) / _ = _
    rw [h,exp_log (hp i),div_one]

def logs (L : Rate Q) : AddSubmonoid (Q → ℝ) where
  carrier := {v | ∃ (n : ℕ) (u : Fin n → Q → ℝ) (c : ℝ),
    (∀ i, Reached L (u i) ∧ ∀ j, 0 < u i j) ∧
    ∀ j, v j = c + ∑ i, log (u i j)}
  zero_mem' := ⟨0,Fin.elim0,0,fun i => Fin.elim0 i,by simp⟩
  add_mem' := by
    rintro v w ⟨n,u,c,h,e⟩ ⟨m,z,d,k,f⟩
    refine ⟨n+m,Fin.append u z,c+d,?_,?_⟩
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]; exact h j
      · rw [Fin.append_right]; exact k j
    intro i
    rw [Pi.add_apply,e,f,Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right]
    ring

omit [Fintype Q] [Nonempty Q] in
theorem one_log (r : Reached L v) (hv : ∀ i, 0 < v i) :
    (fun i => log (v i)) ∈ logs L :=
  ⟨1,fun _ => v,0,fun _ => ⟨r,hv⟩,by simp⟩

omit [Fintype Q] [Nonempty Q] in
theorem constant_log (L : Rate Q) (c : ℝ) : (fun _ : Q => c) ∈ logs L :=
  ⟨0,Fin.elim0,c,fun i => Fin.elim0 i,by simp⟩


theorem Stable.all_lists (g : Stable μ L θ b) (h : v ∈ logs L) :
    Reached (av μ) (soft v) := by
  obtain ⟨n,u,c,h,e⟩ := h
  have he (j) : exp (v j) = exp c * word u j := by
    rw [e,exp_add,exp_sum]
    simp only [exp_log ((h _).2 _),word]
  let q := Dist.uniform Q
  have hp (j) : 0 < word u j := prod_pos fun i _ => (h i).2 _
  have hn : 0 ≤ word u := fun j => (hp j).le
  have hc : total ((q:Q → ℝ) * word u) = (Fintype.card Q:ℝ)⁻¹ * ∑ i, word u i := by
    rw [total,mul_sum]
    rfl
  have hw : weight v = exp c * ∑ i, word u i := by simp only [weight,he,mul_sum]
  have hs : 0 < ∑ i, word u i := sum_pos (fun i _ => hp i) univ_nonempty
  have ht : 0 < total ((q:Q → ℝ) * word u) := by rw [hc]; positivity
  have hy : posterior q ((q:Q → ℝ) * word u) = soft v := by
    apply Dist.ext
    intro i
    rw [post_apply _ (mul_nonneg q.nn hn) ht]
    change (Fintype.card Q:ℝ)⁻¹ * word u i / _ = exp (v i) / weight v
    rw [hc,hw,he]
    field_simp
  have hx := reach_cloud g.valid g.drift_one (fun i => (h i).1) hn (p:=q) ht
  rw [← hy,← g.fixed]
  exact hx

theorem Stable.closed_lists (g : Stable μ L θ b) (h : v ∈ (logs L).topologicalClosure) :
    Reached (av μ) (soft v) :=
  closure_minimal (s:=(logs L : Set (Q → ℝ))) (fun _ hx => g.all_lists hx)
    ((reached_closed (av μ)).preimage (soft_ct Q)) h
end
end Selection.Optimizers
