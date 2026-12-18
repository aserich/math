module
public import Selection.Upper

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L : Rate Q} {R : Rate (Config Q n)}
variable {q : Dist (Config Q n)} {ρ : Trial (Config Q n)} {v : Q → ℝ}
variable {K : Rate Q} {N m d : ℕ} {h δ s : ℝ}
variable {U : Rate (Config Q (n+1))} {T B : ℝ}
variable {P : Rate (Copies Q n)} {F : Config Q n → ℝ} {c : Q}
variable {w : Copies Q n → ℝ}
variable {ε z r d opt : ℝ} {Ψ : Statistic Q} {N : ℕ}

omit [Fintype Q] in
theorem finite_floor (hw : ∀ i, 0 < W i) (s : Finset (Config Q k)) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ z ∈ s, a ≤ W z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,le_rfl,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨a,ha,hl,h⟩ := ih
    refine ⟨min a (W x),lt_min ha (hw x),(min_le_left _ _).trans hl,fun y hy => ?_⟩
    rcases mem_insert.mp hy with h'|h'
    · exact (min_le_right _ _).trans_eq (congrArg W h'.symm)
    exact (min_le_left _ _).trans (h y h')

theorem has_window (hw : ∀ i, 0 < W i) : ∃ a b, Window W a b := by
  obtain ⟨a,ha,hl,h⟩ := finite_floor hw univ
  obtain ⟨b,_,h'⟩ := finite_cap W (fun i => (hw i).le)
  exact ⟨a,max 2 b,ha,hl,le_max_left _ _,fun i =>
    ⟨h i (mem_univ i),(h' i).2.trans (le_max_right _ _)⟩⟩

section
variable (U : Config Q 0 → ℝ)

theorem empty_energy (μ : Trial Q) : energy U μ = phi (U Fin.elim0) := by
  have he : U = fun _ => U Fin.elim0 := funext fun _ => congrArg _ (Subsingleton.elim _ _)
  rw [energy,batch,multi_eq]
  exact congrArg phi ((congrArg (Dist.E _) he).trans (Dist.const _ _))

theorem empty_value (p : Dist Q) (t : ℝ) (μ : Trial Q) :
    value p U t 0 μ = t * phi (U Fin.elim0) := by
  have he : messages t U μ = 0 := by ext f;simp [messages]
  rw [value,he,zero_add,cost_zero,empty_energy]
  simp

theorem empty_gain (n : ℕ) [NeZero n] (t : ℝ) (q : Dist (Config Q n)) :
    gain (graphRate U t) q = n*t * phi (U Fin.elim0) := by
  have he (i : Links n 0) : tupleTest U i = fun _ => U Fin.elim0 :=
    funext fun z => congrArg U (Subsingleton.elim (z ∘ i) Fin.elim0)
  simp only [gain,graph_eq,Fintype.card_fin,Pi.smul_apply,smul_eq_mul,graphUnit,
    draw,he,ridge,q.const,Dist.const]

theorem empty_limit (p : Dist Q) (hw : ∀ z, 0 ≤ U z) (ht : 0 ≤ T) :
    SelectionLimit p U T := by
  obtain ⟨b,hb,h⟩ := finite_cap U hw
  obtain ⟨c,ho⟩ := optimum_exists (Valid.zero hb) h ht p
  apply ho.selection h hb ht
  obtain ⟨μ,_,he,_⟩ := ho
  rw [← he,empty_value]
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  let : NeZero n := ⟨hn.ne'⟩
  let L : Rate (Config Q n) := graphRate U T
  have hc := (graph_valid (V := Fin n) hb h ht).cost_bounds (iid p n)
  rw [funext (empty_gain U n T),av_const] at hc
  change _ = cost (iid p n) L / n
  have he' : cost (iid p n) L = n*T * phi (U Fin.elim0) := le_antisymm hc.2 hc.1
  rw [he',mul_assoc,mul_div_cancel_left₀ _ (cast_pos n).ne']
end

theorem positive_limit (p : Dist Q) (hw : ∀ z, 0 < W z) (ht : 0 ≤ T) :
    SelectionLimit p W T := by
  cases k with
  | zero => exact empty_limit W p (fun z => (hw z).le) ht
  | succ k =>
    obtain ⟨a,b,H⟩ := has_window hw
    exact H.limit (Nat.succ_pos _) p ht

theorem nonnegative_limit (p : Dist Q) (hw : ∀ z, 0 ≤ W z) (ht : 0 ≤ T) :
    SelectionLimit p W T :=
  hard_reduction p hw ht fun _ h => positive_limit p h ht

end
end Selection

