module
public import ModuleSAT.Sweep

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {L M : Kernel G n} {P Q : Ensemble G n} {R : Row G F k n} {v : Fin k → Fin n} {p : Fin n} {u : List (AddSubgroup G)}

variable {X : Type} [Fintype X]

theorem copies_image (p : Dist X) (c : X → AddSubgroup G) (l : ℕ) :
    copies (p.image c) l = (iid p l).image (fun z => ⨅ j, c (z j)) := by
  induction l with
  | zero =>
    apply Dist.ext_E
    intro f
    simp [Dist.image_E]
  | succ l ih =>
    rw [copies_succ,ih,join_comm]
    apply Dist.ext_E
    intro f
    simp only [join_E,Dist.image_E]
    rw [iid_succ]
    apply Dist.eq
    intro x
    apply Dist.eq
    intro z
    apply congrArg f
    ext
    simp [AddSubgroup.mem_iInf,Fin.forall_fin_succ]

def hold (G : Type) [AddCommGroup G] (v : Fin k → Fin n) : Kernel G n :=
  ⨅ i, (⊥ : AddSubgroup G).comap (coord (v i))

omit [Finite G] in
theorem mem_hold {x : Config G n} : x ∈ hold G v ↔ ∀ i, x (v i) = 0 := by
  simp [hold,AddSubgroup.mem_iInf,coord]

omit [Finite G] [Finite F] in
theorem hold_row (r : Row G F k n) : hold G r.2 ≤ (lin r).ker := by
  intro x hx
  exact AddMonoidHom.mem_ker.mpr (by simp [lin,mem_hold.mp hx])

variable [NeZero n]

def pins (n : ℕ) [NeZero n] (G : Type) [AddCommGroup G] [Finite G] (d : ℕ) : Ensemble G n :=
  copies (unary n ⊥) d

def pinned (P : Ensemble G n) (d : ℕ) := P ⊠ₘ pins n G d
def smooth (P : Ensemble G n) (d : ℕ) := sweep d (pinned P)

theorem pins_raw (G : Type) [AddCommGroup G] [Finite G] (n d : ℕ) [NeZero n] :
    pins n G d = (iid (uni n) d).image (hold G) := copies_image _ _ _

theorem pin_row (w : Marks G F k) : Below (pins n G k) (rowCut w n) := by
  intro f hf
  rw [pins_raw,rowCut,Dist.image_E,Dist.image_E,rowLaw,Dist.prod_E]
  exact (w.const _).symm.trans_le (w.mono fun a => Dist.mono _ fun v => hf (hold_row (a,v)))

theorem pin_probe (n : ℕ) [NeZero n] (C : AddSubgroup G) :
    Below (unary n (⊥ : AddSubgroup G)) (unary n C) := by
  intro f hf
  rw [unary,unary,Dist.image_E,Dist.image_E]
  exact Dist.mono _ fun _ => hf fun _ hx => (bot_le (a := C)) hx

theorem pin_spread (h : Spread P a) (d : ℕ) :
    Spread (pinned P d) (a + d * log (Nat.card G)^2) :=
  h.join ((unary_spread ⊥).copies d)

theorem pinned_order (P : Ensemble G n) (h : j ≤ d) :
    Below (pinned P d) (pinned P j) := join_order P (copies_order _ h)

theorem pinned_join (P Q : Ensemble G n) (d : ℕ) :
    pinned (P ⊠ₘ Q) d = pinned P d ⊠ₘ Q := join_move _ _ _

theorem smooth_join (P Q : Ensemble G n) (d : ℕ) :
    smooth (P ⊠ₘ Q) d = smooth P d ⊠ₘ Q := by
  apply Dist.ext_E
  intro f
  simp only [smooth,sweep,Dist.mix_E,pinned_join,join_E]

theorem pinned_add (P : Ensemble G n) (d j : ℕ) :
    pinned P d ⊠ₘ pins n G j = pinned P (d+j) := by
  rw [pinned,pinned,join_assoc,pins,pins,pins,copies_add]

theorem smooth_order (P : Ensemble G n) (d : ℕ) : Below (smooth P d) P := by
  intro f hf
  rw [smooth,sweep,Dist.mix_E]
  exact ((uni (d+1)).mono fun i => join_below P (pins n G i) _ hf).trans_eq (Dist.const _ _)

theorem pinned_cost (P : Ensemble G n) (d : ℕ) :
    P.E hsize - (pinned P d).E hsize ≤ d * log (Nat.card G) :=
  copies_cost P _ (fun U => (unary_drop _ U).trans_le (bill_le _ _)) d

theorem smooth_cost (P : Ensemble G n) (d : ℕ) :
    P.E hsize - (smooth P d).E hsize ≤ d * log (Nat.card G) := by
  rw [smooth,sweep,Dist.mix_E]
  have h (i : Fin (d+1)) : P.E hsize - (pinned P i).E hsize ≤ d * log (Nat.card G) :=
    (pinned_cost P _).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)) (group_nn _))
  have he := (uni (d+1)).mono h
  rwa [Dist.sub,Dist.const,Dist.const] at he

end
end ModuleSAT

