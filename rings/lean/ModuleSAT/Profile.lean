module
public import ModuleSAT.Hold

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {L M : Kernel G n} {P Q : Ensemble G n} {R : Row G F k n} {v : Fin k → Fin n} {p : Fin n} {u : List (AddSubgroup G)}

variable [NeZero n]

def profile (P : Ensemble G n) : Law G := P.mix empirical

def fee (C : AddSubgroup G) (L : Kernel G n) := bill (empirical L) C

theorem profile_E (P : Ensemble G n) (f : Rate G) :
    (profile P).E f = P.E (fun L => (empirical L).E f) := Dist.mix_E _ _ _

theorem profile_order (h : Below P Q) : Below (profile P) (profile Q) := by
  intro f hf
  rw [profile_E,profile_E]
  exact h _ fun _ _ he => empirical_order he f hf

theorem profile_fee (P : Ensemble G n) (C : AddSubgroup G) :
    bill (profile P) C = P.E (fee C) := profile_E P _

theorem fee_mono (C : AddSubgroup G) : Monotone (fee (n := n) C) :=
  fun _ _ h => bill_mono (empirical_order h) C

theorem fee_bounds (C : AddSubgroup G) (L : Kernel G n) :
    fee C L ∈ Set.Icc (0:ℝ) (log (Nat.card G)) :=
  ⟨bill_nn _ _,bill_le _ _⟩

@[simp] theorem fee_bot (L : Kernel G n) : fee ⊥ L = (empirical L).E hsize := bill_bot _

theorem probe_gap (P : Ensemble G n) (C : AddSubgroup G) :
    P.E hsize - (P ⊠ₘ unary n C).E hsize = P.E (fee C) := by
  rw [join_cost]
  exact Dist.eq P fun U => unary_drop C U

theorem profile_smooth (P : Ensemble G n) (d : ℕ) :
    profile (smooth P d) = sweep d (fun i => profile (pinned P i)) := by
  apply Dist.ext_E
  intro f
  simp only [profile_E,sweep,smooth,Dist.mix_E]

theorem gain_sweep (w : Marks G F k) (P : Ensemble G n) (d : ℕ) :
    (uni (d+1)).E (fun i => gain w (profile (pinned P i))) ≤ gain w (profile (smooth P d)) := by
  rw [profile_smooth]
  exact sweep_jensen w (fun _ _ h => profile_order (pinned_order P h)) _

theorem smooth_shift (P : Ensemble G n) (d j : ℕ) {f : Rate (Config G n)}
    (hl : ∀ i, 0 ≤ f i) (hu : ∀ i, f i ≤ b) :
    (smooth P d).E f - (smooth P d ⊠ₘ pins n G j).E f ≤ j * b / (d+1:ℝ) := by
  rw [← smooth_join]
  have he (i : ℕ) : pinned (P ⊠ₘ pins n G j) i = pinned P (i+j) := by
    rw [pinned_join,pinned_add]
  simp only [smooth,sweep,Dist.mix_E,he,← Dist.sub]
  exact sweep_shift d j (fun i => (pinned P i).E f)
    (fun _ => Dist.nonneg _ hl) (fun _ => (Dist.mono _ hu).trans_eq (Dist.const _ _))

theorem smooth_stable (P : Ensemble G n) (d : ℕ) (h : Below (pins n G j) Q)
    {f : Rate (Config G n)} (hf : Monotone f) (hl : ∀ i, 0 ≤ f i) (hu : ∀ i, f i ≤ b) :
    (smooth P d).E f - (smooth P d ⊠ₘ Q).E f ≤ j * b / (d+1:ℝ) :=
  (sub_le_sub le_rfl (join_order _ h _ hf)).trans (smooth_shift P d j hl hu)

theorem fee_stable (P : Ensemble G n) (d : ℕ) (h : Below (pins n G j) Q)
    (C : AddSubgroup G) :
    (smooth P d).E (fee C) - (smooth P d ⊠ₘ Q).E (fee C) ≤
      j * log (Nat.card G) / (d+1:ℝ) :=
  smooth_stable P d h (fee_mono C) (fun _ => (fee_bounds C _).1) (fun _ => (fee_bounds C _).2)

theorem fee_move (P : Ensemble G n) (d : ℕ) (w : Marks G F k) (C : AddSubgroup G) :
    bill (profile (smooth P d)) C - bill (profile (smooth (P ⊠ₘ rowCut w n) d)) C ≤
      k * log (Nat.card G) / (d+1:ℝ) := by
  rw [profile_fee,profile_fee,smooth_join]
  exact fee_stable _ _ (pin_row w) _

end
end ModuleSAT

