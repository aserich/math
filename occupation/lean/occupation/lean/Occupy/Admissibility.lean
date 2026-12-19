module
public import Occupy.SimpleLimit
public import Occupy.Nonintegral

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}
variable {A : Batch r s d}

def indices (r s d : ℕ) := (atTop : Filter ℕ) ⊓ 𝓟 {n | r+s ∣ d*n ∧ r+s ∣ r*n}

theorem indices_ne (P : Params r s d) : (indices r s d).NeBot := by
  let f := fun i : ℕ => (r+s)*i
  have he : Tendsto f atTop (indices r s d) := by
    refine tendsto_inf.mpr ⟨tendsto_atTop_mono
      (f:=id) (fun i => Nat.le_mul_of_pos_left i (Nat.add_pos_left P.hr s)) tendsto_id,
      tendsto_principal.mpr (Eventually.of_forall ?_)⟩
    exact fun i => ⟨⟨d*i,by unfold f; ring⟩,⟨r*i,by unfold f; ring⟩⟩
  exact he.neBot

theorem admissible_batch (P : Params r s d) (hn : 0 < n)
    (hm : r+s ∣ d*n) (ha : r+s ∣ r*n) :
    ∃ X : Batch r s d, X.n = n ∧ X.m = d*n/(r+s) := by
  let a := r*n/(r+s)
  let m := d*n/(r+s)
  have hk := Nat.add_pos_left P.hr s
  have em : (r+s)*m = d*n := Nat.mul_div_cancel' hm
  have ea : (r+s)*a = r*n := Nat.mul_div_cancel' ha
  have he : d*a = m*r := by
    apply Nat.eq_of_mul_eq_mul_left hk
    calc
      _ = d*((r+s)*a) := by ring
      _ = (r+s)*m*r := by rw [ea,em]; ring
      _ = _ := by ring
  have hb : d*(n-a)=m*s := by
    rw [Nat.mul_sub,he,← em,Nat.add_mul,mul_comm m r,Nat.add_sub_cancel_left,mul_comm]
  have hv : a ≤ n := Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  have hg : 0 < m := Nat.pos_of_mul_pos_left (em.symm ▸ (Nat.mul_pos P.hd hn))
  exact ⟨⟨a,n-a,m,hg,he,hb⟩,Nat.add_sub_of_le hv,rfl⟩

theorem indices_pass (P : Params r s d) {p : ℕ → ℕ → Prop}
    (h : ∀ᶠ X in large r s d, p X.n X.m) :
    ∀ᶠ n in indices r s d, p n (d*n/(r+s)) := by
  obtain ⟨M,hM⟩ := large_iff.mp h
  rw [indices,eventually_inf_principal]
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (M*(r+s))] with i hi h j
  obtain ⟨X,rfl,hm⟩ := admissible_batch P hi j.1 j.2
  rw [← hm]
  apply hM
  apply Nat.le_of_mul_le_mul_right _ (Nat.add_pos_left P.hr s)
  rw [← X.balance]
  exact h.trans (Nat.le_mul_of_pos_left _ P.hd)

theorem index_limit (P : Params r s d) (F : ℕ → ℕ → ℝ)
    (h : Tendsto (fun X => F X.n X.m) (large r s d) (𝓝 x)) :
    Tendsto (fun n => F n (d*n/(r+s))) (indices r s d) (𝓝 x) := by
  apply tendsto_iff_eventually.mpr
  intro p hp
  exact indices_pass P (p:=fun n m => p (F n m)) (h.eventually hp)

open scoped Classical in
def graphChance (r s d n m : ℕ) (p : ℝ → Prop) :=
  (((graphs n m d (r+s)).filter (fun G => p (graphZ r G))).card:ℝ) /
    (graphs n m d (r+s)).card

theorem dense_below (P : Params r s d) (sub : (d:ℝ) < critical r s)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => graphChance r s d n (d*n/(r+s))
      (fun z => 0 < z ∧ |log z / n - density r s d| < ε)) (indices r s d) (𝓝 1) := by
  refine index_limit P (fun n m => graphChance r s d n m
    (fun z => 0 < z ∧ |log z / n - density r s d| < ε)) ?_
  refine (graphs_below P sub hε).congr fun X => ?_
  classical
  unfold graphChance
  rw [prob_card]
  congr 2

theorem empty_above (P : Params r s d) (sup : critical r s < d) :
    Tendsto (fun n => graphChance r s d n (d*n/(r+s)) (fun z => 0 < z))
      (indices r s d) (𝓝 0) := by
  refine index_limit P (fun n m => graphChance r s d n m (fun z => 0 < z)) ?_
  refine (graphs_above P sup).congr fun X => ?_
  unfold graphChance
  rw [prob_card]

end
end Occupy
