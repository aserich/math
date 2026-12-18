module
public import Optimizers.Synergy

@[expose] public section
namespace Selection.Optimizers
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L K : Rate Q} {μ ν : Trial Q} {v : Q → ℝ}
variable {N m : ℕ} {h δ s ε T z r opt : ℝ} {Ψ : Statistic Q}
variable {J : Type} [Fintype J] {V : J → Q → ℝ}

def Best (p : Dist Q) (W : Config Q k → ℝ) (t c : ℝ) (μ : Trial Q) : Prop :=
  response p W t 0 μ = μ ∧ value p W t 0 μ = c

omit [Fintype Q] in
theorem larger (ha : 0 ≤ a) (hv : v ∈ box Q a b) : v ∈ box Q 0 b :=
  fun i => ⟨ha.trans (hv i).1,(hv i).2⟩

theorem gain_one (H : Window W a b) (hk : 1 ≤ k) (ht : 0 ≤ T)
    (hs : 0 ≤ s) (hv : v ∈ box Q a b) (hm : Best p W T opt μ) (hd : 0 < δ) :
    ∀ᶠ n in atTop,
      opt + s * probe μ v < free p n W T (s • point v) / n + δ := by
  obtain ⟨ν,hf,hg⟩ := forward_support (Valid.zero H.one) H.bound ht hs
    (larger H.pos.le hv) hm.1
  rw [zero_add] at hf
  rw [zero_add,hm.2] at hg
  exact (one_lower H hk ht hs hv hd hf).mono fun _ hn => hg.trans_lt hn

variable {ι : Type} {S : Finset ι} {w : ι → Q → ℝ} {x : ι → Trial Q}

omit [Fintype Q] in
theorem ok_sum (ha : 0 ≤ a) (hb : 1 ≤ b) (hw : ∀ i ∈ S, w i ∈ box Q a b) :
    Valid (∑ i ∈ S, point (w i)) b :=
  valid_sum S hb fun i hi => Valid.point hb (larger ha (hw i hi))

theorem gain_sum (H : Window W a b) (hk : 1 ≤ k) (ht : 0 ≤ T)
    (ho : Optimum p W T 0 opt) (hs : 0 ≤ s)
    (hw : ∀ i ∈ S, w i ∈ box Q a b) (hx : ∀ i ∈ S, Best p W T opt (x i)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      opt + s * (∑ i ∈ S, probe (x i) (w i)) <
        free p n W T (s • ∑ i ∈ S, point (w i)) / n + δ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro δ hd
    obtain ⟨μ,h,e,_⟩ := ho
    filter_upwards [H.lower hk p ht hd] with n hn
    simpa only [e,sum_empty,smul_zero,mul_zero,add_zero,density_eq] using hn μ h
  | @insert i S hi ih =>
    intro δ hd
    have hu := gain_one H hk ht hs (hw i (mem_insert_self _ _)) (hx i (mem_insert_self _ _))
      (show 0 < δ/3 by positivity)
    have hw' : ∀ j ∈ S, w j ∈ box Q a b := fun j hj => hw j (mem_insert_of_mem hj)
    have h₀ := ih hw' (fun j hj => hx j (mem_insert_of_mem hj)) (δ/3) (by positivity)
    filter_upwards [h₀,hu,H.upper hk ht ho (show 0 < δ/3 by positivity),eventually_gt_atTop 0]
      with n hbase hstep hsum hn
    let : NeZero n := ⟨hn.ne'⟩
    have hv := (ok_sum H.pos.le H.one hw').scale hs
    have hpt := (Valid.point H.one (larger H.pos.le (hw i (mem_insert_self _ _)))).scale hs
    have hsup := div_le_div_of_nonneg_right (superadditive hv hpt H.bound ht p n) (cast_pos n).le
    rw [sub_div,sub_div] at hsup
    rw [density_eq] at hsum
    rw [sum_insert hi,sum_insert hi,smul_add,add_comm (s • point (w i))]
    linarith

end
end Selection.Optimizers
