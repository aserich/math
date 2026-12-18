module
public import Optimizers.AtProbe

@[expose] public section
namespace Selection.Optimizers
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L K : Rate Q} {μ ν : Trial Q} {v : Q → ℝ}
variable {N m : ℕ} {h δ s ε T z r opt : ℝ} {Ψ : Statistic Q}
variable {J : Type} [Fintype J] {V : J → Q → ℝ}

/-- Include the requested probe exactly as one of the mesh coordinates. -/
theorem one_lower (H : Window W a b) (hk : 1 ≤ k)
    (ht : 0 ≤ T) (hs : 0 ≤ s) (hv : v ∈ box Q a b) (hd : 0 < δ)
    (hf : response p W T (s • point v) μ = μ) :
    ∀ᶠ n in atTop,
      value p W T (s • point v) μ < free p n W T (s • point v) / n + δ := by
  obtain ⟨C,hc,hC⟩ := phi_cap b
  have hd' : 0 < δ/2 := by positivity
  obtain ⟨e,he,hsmall⟩ := scale_small ((6*(k:ℝ)+2)*T+s) hd'
  obtain ⟨m,U,f⟩ := exists_mesh Q b H.pos he
  let V : Option (Fin m) → Q → ℝ := fun i => i.elim v U
  have g : Mesh V a b e := by
    refine ⟨fun i => ?_, fun w hw => ?_⟩
    · cases i with
      | none => exact hv
      | some i => exact f.mem i
    · obtain ⟨i,hi⟩ := f.covers w hw
      exact ⟨some i,hi⟩
  let x : Option (Fin m) → ℝ := fun i => i.elim s (fun _ => 0)
  have ex : probes V x = s • point v := by simp [probes,Fintype.sum_option,x,V]
  let M := max s (C * (T*k) / e)
  have hx : x ∈ box _ 0 M := by
    intro i
    cases i with
    | none => exact ⟨hs,le_max_left _ _⟩
    | some i => exact ⟨le_rfl,hs.trans (le_max_left _ _)⟩
  have hm : C * (T*k) ≤ e*M := (div_le_iff₀' he).mp (le_max_right _ _)
  obtain ⟨h,hh,hl⟩ := scale_small (C * (Fintype.card Q + mass (netRate V))) hd'
  obtain ⟨r,hr,hu⟩ := g.no_contact H p T (Fintype.card (Option (Fin m)) * M) hh he
  let : NeZero r := ⟨hr⟩
  filter_upwards [hu,eventually_gt_atTop 0] with n hn hn'
  let : NeZero n := ⟨hn'.ne'⟩
  rw [← ex] at hf ⊢
  have h1 := lower_estimate H g hk ht hh.le he hc.le hC hx hm hn hf
  have h2 := avg_le_free (g.probes_marked H hx).toValid p n (r*n)
    H (g.marked H.pos.le H.one).toValid ht hh.le hc.le hC
  have h3 : mass (probes V x) = s := by simp [probes_mass,Fintype.sum_option,x]
  rw [h3] at h1
  unfold penalty at h1
  linarith

end
end Selection.Optimizers
