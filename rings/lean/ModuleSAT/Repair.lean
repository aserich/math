module
public import ModuleSAT.Variation
public import ModuleSAT.Damping
public import ModuleSAT.Select
public import ModuleSAT.Mass

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}

theorem blank_mass (w : Marks G F k) (ht : 0 ≤ t) (μ : Law G) :
    exp (-(t*k)) ≤ update w t 0 μ ⊤ := by
  have he := predict_eq w ht ⊤ μ
  have ha (ν : Law G) : alive ⊤ ν = ν ⊤ := by
    unfold alive above
    simp only [top_le_iff,Dist.test]
  rw [ha] at he
  rw [← he,predict,exp_le_exp,neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (hazards_bounds w _ μ).2 ht

theorem pin_update (w : Marks G F k) (ht : 0 ≤ t) (μ : Law G) (hs : 0 ≤ s)
    (f : Rate G) :
    (update w t (needle ⊥ s) μ).E f =
      f ⊥ + exp (-s) * ((update w t 0 μ).E f - f ⊥) := by
  unfold update rates
  rw [zero_add,site_add (needle_nn _ hs) (smul_nonneg ht (inbox_nn _ _)),
    join_E,site_needle_E ⊥ hs]
  simp

theorem bottom_order (μ : Law G) : Below (point ⊥) μ := by
  intro f hf
  rw [point_E]
  exact (μ.const _).symm.trans_le (μ.mono fun _ => hf bot_le)

theorem top_charge (w : Marks G F k) (ht : 0 ≤ t) (μ : Law G)
    {f : Rate G} (hf : Monotone f) :
    exp (-(t*k)) * (f ⊤ - f ⊥) ≤ (update w t 0 μ).E f - f ⊥ := by
  let ν := update w t 0 μ
  have hh := ν.term (f := fun x => f x - f ⊥) (fun _ => sub_nonneg.mpr (hf bot_le)) ⊤
  rw [Dist.sub,Dist.const] at hh
  exact (mul_le_mul_of_nonneg_right (blank_mass w ht μ) (sub_nonneg.mpr (hf bot_le))).trans hh

def pinShare (w : Marks G F k) (t : ℝ) (μ : Law G) :=
  exp (t*k) * (variation (update w t 0 μ) μ / 2)

theorem share_nn (w : Marks G F k) (t : ℝ) (μ : Law G) : 0 ≤ pinShare w t μ :=
  mul_nonneg (Real.exp_pos _).le (div_nonneg (variation_nn _ _) (by norm_num))

/-- The probability of no incoming messages pays for any mismatch of
    increasing tests. A single scalar pin restores the order. -/
theorem repair_order (w : Marks G F k) (ht : 0 ≤ t)
    (hs : 0 ≤ s) (he : exp (-s) = 1 - pinShare w t μ) :
    Below (update w t (needle ⊥ s) μ) μ := by
  intro f hf
  rw [pin_update w ht μ hs,he]
  have hu := (variation_near (update w t 0 μ) μ).range (f := f)
    (fun _ => hf bot_le) (fun _ => hf le_top) (hf bot_le)
  have hh := mul_le_mul_of_nonneg_left (top_charge w ht μ hf) (share_nn w t μ)
  have hd : pinShare w t μ * (exp (-(t*k)) * (f ⊤ - f ⊥)) =
      (f ⊤ - f ⊥) * variation (update w t 0 μ) μ / 2 := by
    rw [pinShare,exp_neg]
    have := Real.exp_pos (t*k)
    field_simp
  rw [hd] at hh
  linarith

end
end ModuleSAT

