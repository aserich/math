module
public import ModuleSAT.Size

@[expose] public section
namespace ModuleSAT
open Real Finset Fintype
noncomputable section

variable {G F A : Type*} [AddCommGroup G] [AddCommGroup F] [AddCommGroup A]

/-- Logarithmic deficit for two prior homogeneous solution groups U ≤ V.
    U uses exact rows and V uses the rows reduced modulo a target group. -/
def loss (U V : AddSubgroup G) (h : ℝ) : ℝ := h + hsize U - hsize V

variable [Finite G] [Finite F]

omit [Finite F] in
/-- The kernel for a quotient constraint is the inverse image of H. -/
theorem inverse_size (B : G →+ F) (H : AddSubgroup F) :
    hsize (H.comap B) = hsize B.ker + hsize (B.range ⊓ H) := by
  have h := image_cost (H.comap B) B
  rw [AddSubgroup.map_comap_eq, cost, inf_eq_right.mpr (B.ker_le_comap H)] at h
  linarith

/-- The exact deficit equals the log index of attainable targets. -/
theorem loss_eq_index (B : G →+ F) (H : AddSubgroup F) :
    loss B.ker (H.comap B) (hsize H) = log (B.range.relIndex H : ℝ) := by
  rw [loss, inverse_size, index_cost, cost, inf_comm]
  ring

theorem loss_eq_zero (B : G →+ F) (H : AddSubgroup F) :
    loss B.ker (H.comap B) (hsize H) = 0 ↔ H ≤ B.range := by
  rw [loss_eq_index, index_cost]
  constructor
  · intro hz
    by_contra hn
    have hp := cost_ge hn
    exact (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).not_ge (hp.trans_eq hz)
  · intro h
    rw [cost, inf_eq_left.mpr h, sub_self]

/-- One fresh row, before and after passing to the quotient. -/
theorem insertion (U V : AddSubgroup G) (h : ℝ) (A : G →+ F) (H : AddSubgroup F) :
    loss (U ⊓ A.ker) (V ⊓ H.comap A) (h + hsize H) - loss U V h =
       hsize (V.map A ⊔ H) - hsize (U.map A) := by
  have he := image_cost U A
  have hq := slice_cost V A H
  unfold cost at he hq
  unfold loss
  linarith

theorem insertion_mono {U V : AddSubgroup G} (hu : U ≤ V)
    (h : ℝ) (A : G →+ F) (H : AddSubgroup F) :
    loss U V h ≤ loss (U ⊓ A.ker) (V ⊓ H.comap A) (h + hsize H) := by
  rw [← sub_nonneg, insertion]
  exact sub_nonneg.mpr (hsize_mono (le_trans (AddSubgroup.map_mono hu) le_sup_left))

theorem insertion_strict {U V : AddSubgroup G} (hu : U ≤ V)
    (h : ℝ) (A : G →+ F) (H : AddSubgroup F) (hmiss : ¬ H ≤ U.map A) :
    log 2 ≤ loss (U ⊓ A.ker) (V ⊓ H.comap A) (h + hsize H) - loss U V h := by
  rw [insertion]
  have hc := cost_ge hmiss
  rw [← sup_cost, sup_comm] at hc
  exact hc.trans (sub_le_sub (hsize_mono (sup_le_sup (AddSubgroup.map_mono hu) le_rfl)) le_rfl)

omit [Finite G] [Finite F] in
/-- The isolated-image test at an index e is exactly the output test on
    the kernel of the other rows. -/
theorem delete_test {E : Type*} [DecidableEq E] (B : G →+ (E → F))
    (e : E) (H : AddSubgroup F) :
    Good B.range H e ↔ ∀ y ∈ H, ∃ x, B x e = y ∧ ∀ f, f ≠ e → B x f = 0 := by
  constructor
  · intro h y hy
    obtain ⟨x,hx⟩ := AddMonoidHom.mem_range.mp (h _ hy)
    exact ⟨x, by simp [hx], fun f hf => by simp [hx, Pi.single_eq_of_ne hf]⟩
  · intro h y hy
    obtain ⟨x,hx,hz⟩ := h _ hy
    refine AddMonoidHom.mem_range.mpr ⟨x, ?_⟩
    funext f
    by_cases hf : f = e
    · subst f; simpa
    rw [hz f hf, Pi.single_eq_of_ne hf]

end
end ModuleSAT

