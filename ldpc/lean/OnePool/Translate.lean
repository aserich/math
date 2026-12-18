module
public import OnePool.Fibre

@[expose] public section
namespace OnePool
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {X Y : Type} {k d m n : ℕ} {a b c : ℝ} {D : Fin k → Rate X}
  {L K : Rate X} {g : X → X → X} {C E : X → Prop}

variable [Fintype X] [DecidableEq X] {F : Finset X}

theorem flat_mass (hF : F.Nonempty) (u : X → ℝ) (t : ℝ)
    (hu : ∀ x, (x ∈ F → u x = t) ∧ (x ∉ F → u x = 0)) :
    u = total u • ((lottery hF) : X → ℝ) := by
  have he : u = fun x => if x ∈ F then t else 0 := by
    funext x
    split
    · exact (hu x).1 ‹_›
    exact (hu x).2 ‹_›
  have ht : total u = (F.card:ℝ) * t := by
    rw [total,he,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul]
  have hc : (F.card:ℝ) ≠ 0 := by exact_mod_cast ne_of_gt (card_pos.mpr hF)
  funext x
  rw [Pi.smul_apply,smul_eq_mul,lottery_at,ht]
  by_cases hx : x ∈ F
  · rw [ite_eq_left hx,(hu x).1 hx]
    field_simp
  rw [ite_eq_right hx,(hu x).2 hx,mul_zero]

theorem translated (e : X → Equiv.Perm X) (p : Selection.Dist X)
    (hu : ∀ x y, p x = p y) (hF : F.Nonempty)
    (he : ∀ x, C x ↔ x ∈ F) {v : X → ℝ}
    (hv : Fibre (fun z => e z) C v) :
    ∃ z, ((p : X → ℝ) * v) ∘ e z = p.E v • ((lottery hF) : X → ℝ) := by
  by_cases h : ∃ z, v z ≠ 0
  · obtain ⟨z,hz⟩ := h
    refine ⟨z,?_⟩
    have hh : total (((p : X → ℝ)*v) ∘ e z) = p.E v :=
      Equiv.sum_comp (e z) (fun x => p x * v x)
    rw [← hh]
    refine flat_mass hF _ (p z * v z) fun x => ?_
    have hx := hv.2 z hz x
    rw [he x] at hx
    exact ⟨fun hm => congrArg₂ (· * ·) (hu _ z) (hx.1 hm),
      fun hn => by simp [hx.2 hn]⟩
  have hz : v = 0 := funext fun x => by simpa using not_not.mp (fun h' => h ⟨x,h'⟩)
  obtain ⟨z,_⟩ := hF
  exact ⟨z,by simp [hz,Selection.Dist.E]⟩


end
end OnePool
