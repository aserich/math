module
public import ModuleSAT.TwoProduct
public import ModuleSAT.TwoTrial

@[expose] public section
namespace ModuleSAT.TwoForm
open Real Finset Filter Topology
noncomputable section

variable {F : Type} [AddCommGroup F] [Fintype F] {k : ℕ} {t u ρ : ℝ}

def gap (k : ℕ) (ρ t u : ℝ) :=
  let s := t*xorRate k u
  exp (-(ρ*s)) + exp (-((1-ρ)*s)) - 2 + s - (k-1:ℝ)*t*u^k

theorem scalar.trial_loss (h : scalar F) (hr : ρ ∈ Set.Icc (0:ℝ) 1) (ht : 0 ≤ t)
    (μ : Law (F × F)) (k : ℕ) :
    trialLoss (iid (pair F hr) k) t μ = log (Nat.card F) * gap k ρ t (z (pair F hr) μ) := by
  have hw := (pair_onto (F := F) hr).full k
  have hc : firstCost (inbox (iid (pair F hr) k) μ) ⊤ =
      xorRate k (z (pair F hr) μ) * log (Nat.card F) := by
    rw [firstCost,h.arrivals _ _ _ _ (cost_top _)]
    congr 1
    refine (eq_on_pos _ (g := fun _ => log (Nat.card F)) ?_).trans (Dist.const _ _)
    intro a ha
    rw [← image_cost,AddSubgroup.map_top_of_surjective _ (pair_onto hr _ ha),hsize_top]
  have he := h.mean hr ht μ k
  rw [update,rates,zero_add] at he
  rw [hw.trialLoss_eq,h.misses,redundant,along,hc,hsize_top,size_product,he,gap]
  ring

theorem scalar.loss_zero [Nontrivial F] (h : scalar F) (hr : ρ ∈ Set.Icc (0:ℝ) 1)
    (ht : 0 ≤ t) (k : ℕ) :
    rankLoss (iid (pair F hr) k) t = 0 ↔ ∀ u ∈ Set.Icc (0:ℝ) 1, gap k ρ t u ≤ 0 := by
  have hl := log_pos (show (1:ℝ) < Nat.card F by rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.one_lt_card)
  constructor
  · intro he u hu
    obtain ⟨μ,hm,hb⟩ := h.trial (pair_onto hr) (k := k) ht hu
    apply nonpos_of_mul_nonpos_right _ hl
    rw [← hm,← h.trial_loss hr ht]
    exact (add_le_add (sub_le_sub hb le_rfl) le_rfl).trans_eq he
  intro he
  refine le_antisymm ?_ (rankLoss_nn _ ht)
  obtain ⟨μ,_,hb,_⟩ := chosen (iid (pair F hr) k) ht le_rfl
  rw [rankLoss,← hb]
  exact (h.trial_loss hr ht μ k).trans_le (mul_nonpos_of_nonneg_of_nonpos hl.le (he _ (z_mem _ _)))

variable {q : Dist F}

def varied (q : Dist F) := ∃ x y, 0 < q x ∧ 0 < q y ∧ x ≠ y

theorem varied.nonzero (h : varied q) {G : Type} [AddCommGroup G] [Fintype G]
    (p : Dist (G →+ F)) (k : ℕ) (v : G) : targets p q k v ≠ ⊥ := by
  obtain ⟨x,y,hx,hy,hxy⟩ := h
  obtain ⟨a,ha⟩ := (iid p k).positive
  intro he
  have hv := targets_le.mp he.le a ha
  exact hxy ((sub_eq_zero.mp (AddSubgroup.mem_bot.mp (hv x hx))).trans
    (sub_eq_zero.mp (AddSubgroup.mem_bot.mp (hv y hy))).symm)

theorem scalar.feasible [Nontrivial F] (h : scalar F) (hq : varied q)
    (hr : ρ ∈ Set.Icc (0:ℝ) 1) (ht : 0 ≤ t) (k : ℕ) :
    t ∈ feasibleRates (pair F hr) q k ↔ ∀ u ∈ Set.Icc (0:ℝ) 1, gap k ρ t u ≤ 0 := by
  have he (v : F × F) := (h _).resolve_left (hq.nonzero (pair F hr) k v)
  simp only [feasibleRates,Set.mem_ofPred_eq,ht,true_and,he,pressure_top _ ht,h.loss_zero hr ht,
    exists_const]

end
end ModuleSAT.TwoForm
