module
public import ModuleSAT.Joint

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {L M : Kernel G n} {P Q : Ensemble G n} {R : Row G F k n} {v : Fin k → Fin n} {p : Fin n} {u : List (AddSubgroup G)}
  {K K' : Kernel G (n+1)} {A A' : Ensemble G (n+1)}

def wide (P : Ensemble G n) : Ensemble G (n+1) := P.image widen

theorem wide_E (P : Ensemble G n) (f : Rate (Config G (n+1))) :
    (wide P).E f = P.E fun L => f (widen L) := Dist.image_E _ _ _

theorem wide_join (P Q : Ensemble G n) : wide (P ⊠ₘ Q) = wide P ⊠ₘ wide Q := by
  apply Dist.ext_E
  intro f
  simp only [wide_E,join_E,widen_inf]

@[simp] theorem wide_top : wide (point (⊤ : Kernel G n)) = point ⊤ := by
  apply Dist.ext_E
  intro f
  simp [wide_E]

theorem wide_copies (P : Ensemble G n) (m : ℕ) :
    wide (copies P m) = copies (wide P) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [copies_succ,copies_succ,wide_join,ih]

theorem wide_commute {f : Kernel G (n+1) → Kernel G n}
    (h : ∀ K L, f (K ⊓ widen L) = f K ⊓ L) (A : Ensemble G (n+1)) (P : Ensemble G n) :
    (A ⊠ₘ wide P).image f = A.image f ⊠ₘ P := by
  apply Dist.ext_E
  intro g
  simp only [Dist.image_E,join_E,wide_E,h]

variable [NeZero n]

def oldPins (A : Ensemble G (n+1)) (d : ℕ) :=
  A ⊠ₘ wide (smooth (point (⊤ : Kernel G n)) d)

theorem oldPins_join (A A' : Ensemble G (n+1)) (d : ℕ) :
    oldPins (A ⊠ₘ A') d = oldPins A d ⊠ₘ A' := join_move _ _ _

theorem oldPins_wide (P : Ensemble G n) (d : ℕ) :
    oldPins (wide P) d = wide (smooth P d) := by
  rw [oldPins,← wide_join,join_comm,← smooth_join,top_join]

theorem frozen_law (A : Ensemble G (n+1)) (d : ℕ) :
    (oldPins A d).image frozen = smooth (A.image frozen) d := by
  rw [oldPins,wide_commute frozen_cut,join_comm,← smooth_join,top_join]

theorem down_law (A : Ensemble G (n+1)) (d : ℕ) :
    (oldPins A d).image down = smooth (A.image down) d := by
  rw [oldPins,wide_commute down_cut,join_comm,← smooth_join,top_join]

theorem oldPins_E (A : Ensemble G (n+1)) (d : ℕ) (f : Rate (Config G (n+1))) :
    (oldPins A d).E f = (uni (d+1)).E fun i => (A ⊠ₘ wide (pins n G i)).E f := by
  rw [oldPins,join_comm,join_E,wide_E,smooth,sweep,Dist.mix_E]
  apply Dist.eq
  intro i
  rw [pinned,top_join,join_comm,join_E,wide_E]

theorem oldPins_shift (A : Ensemble G (n+1)) (d j : ℕ)
    {f : Rate (Config G (n+1))} (h : ∀ K, f K ∈ Set.Icc (0:ℝ) b) :
    (oldPins A d).E f - (oldPins A d ⊠ₘ wide (pins n G j)).E f ≤ j * b / (d+1:ℝ) := by
  rw [← oldPins_join,oldPins_E,oldPins_E,← Dist.sub]
  have he (i : ℕ) : A ⊠ₘ wide (pins n G j) ⊠ₘ wide (pins n G i) =
      A ⊠ₘ wide (pins n G (i+j)) := by
    rw [join_assoc,← wide_join,join_comm (pins n G j),pins,pins,pins,copies_add]
  simp only [he]
  exact sweep_shift d j (fun i => (A ⊠ₘ wide (pins n G i)).E f)
    (fun _ => (Dist.bounds _ h).1) (fun _ => (Dist.bounds _ h).2)

/-- Swapping a pin at the distinguished vertex with one at a random
    ordinary vertex. This estimate needs no symmetry between the two. -/
theorem freeze_price (A : Ensemble G (n+1)) (d : ℕ) :
    (oldPins A d).E (fun K => fee ⊥ (down K)) - (oldPins A d).E (fun K => fee ⊥ (frozen K)) ≤
      log (Nat.card G) / (d+1:ℝ) := by
  have hh (K : Kernel G (n+1)) :
      fee ⊥ (down K) - fee ⊥ (frozen K) =
      hsize (root K) - (wide (unary n ⊥)).E (fun L => hsize (root (K ⊓ L))) := by
    unfold fee
    rw [← unary_drop,← unary_drop,← Dist.sub,wide_E]
    simp only [root_gap,Dist.sub,Dist.const]
  have he := oldPins_shift A d 1 (f := fun K => hsize (root K))
    (b := log (Nat.card G)) (fun K => ⟨hsize_nonneg _,
      (hsize_mono le_top).trans_eq hsize_top⟩)
  rw [← Dist.sub]
  simp only [hh,Dist.sub]
  simpa only [pins,copies_succ,copies_zero,top_join,join_E,Nat.cast_one,one_mul] using he

end
end ModuleSAT

