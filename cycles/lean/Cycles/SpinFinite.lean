module
public import Cycles.Spins
public import Cycles.FKFinite

@[expose] public section
namespace Cycles.System
noncomputable section
open Finset Real Filter Topology
open scoped Classical

abbrev Trial (b s : ℕ) := Rule (Interaction b) (Spin b) s

variable {b s d : ℕ} {D : ℝ} (G : System b)

/-- The ordered-spin trial, using the common convention that the probability
of a tail event is tested against the current uniform. -/
def value (p : Trial b s) := (p.use G.net).value G.energy / G.n
def optimum (s : ℕ) := ⨆ p : Trial b s, G.value p

def constant (b d : ℕ) (D : ℝ) := 2 * ((b:ℝ)+1) * (1 + (cost d D)^2)

theorem upper (p : Trial b s) : G.value p ≤ G.P :=
  div_le_div_of_nonneg_right ((p.use G.net).upper _) G.n_pos.le

theorem choice_of_scales (s : ℕ) : 2*(s/2+1-1) ≤ s := by omega

theorem rate (d : ℕ) (D : ℝ) (s : ℕ) (hs : 1 ≤ s) :
    ((Fintype.card (Spin b):ℝ) * G.n * (1 + (cost d D)^2) / √((s/2+1:ℕ):ℝ)) / G.n ≤
      constant b d D / √(s:ℝ) := by
  have ht : 0 < (s:ℝ) := by exact_mod_cast hs
  have hm : (s:ℝ) ≤ 4*((s/2+1:ℕ):ℝ) := by exact_mod_cast (by omega : s ≤ 4*(s/2+1))
  have ha : √(s:ℝ) ≤ 2 * √((s/2+1:ℕ):ℝ) := by
    apply (Real.sqrt_le_iff).mpr
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact ⟨by positivity,by norm_num; exact_mod_cast hm⟩
  have hn := G.n_pos
  have hp : 0 < √((s/2+1:ℕ):ℝ) := by positivity
  rw [show Fintype.card (Spin b) = b+1 from Fintype.card_fin _,Nat.cast_succ,constant]
  field_simp
  linarith

variable {G}
theorem near_rule (h : G.Admissible d D) (s : ℕ) (hs : 1 ≤ s) :
    ∃ p : Trial b s, G.P ≤ G.value p + constant b d D / √(s:ℝ) := by
  obtain ⟨L,hc,he⟩ := ScanLaw.finite_comparison h.local_cost h.attractive
    (H := G.energy) (C := 0) (fun _ => le_rfl) (fun _ => by rw [add_zero])
    s (s/2+1) (by omega) (choice_of_scales s)
  let P := L.lift G.net.frame s hc
  have hp : P.Local G.net.frame s := L.lift_local _ _ hc
  refine ⟨Rule.extend (G := G.net) P hp,?_⟩
  rw [value,Rule.extend_value,show P.value G.energy = L.value G.energy from L.lift_value _ _ hc _]
  rw [add_zero] at he
  refine (div_le_div_of_nonneg_right he G.n_pos.le).trans ?_
  rw [add_div]
  exact add_le_add le_rfl (G.rate d D s hs)

/-- Ordered-spin finite comparison, with an explicit uniform constant. -/
theorem finite (h : G.Admissible d D) (s : ℕ) (hs : 1 ≤ s) :
    0 ≤ G.P - G.optimum s ∧ G.P - G.optimum s ≤ constant b d D / √(s:ℝ) := by
  obtain ⟨p,hp⟩ := near_rule h s hs
  have hb : BddAbove (Set.range (fun p : Trial b s => G.value p)) :=
    ⟨G.P, Set.forall_mem_range.mpr (G.upper (s := s))⟩
  exact ⟨sub_nonneg.mpr (ciSup_le G.upper),sub_le_iff_le_add'.mpr
    (hp.trans (add_le_add (le_ciSup hb p) le_rfl))⟩

theorem vanish (b d : ℕ) (D : ℝ) :
    Tendsto (fun s : ℕ => constant b d D / √(s:ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

end
end Cycles.System
