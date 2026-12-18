module
public import UE.GapEvent

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
  {k n m l j h D : ℕ} {a b c t r p s ε δ : ℝ}
variable {F G : Board V} {S T : Finset V}
variable {P : UE.Dist V} {R : UE.Dist (Row V k)}
  {x : Table V m k} {y : Config V j}
variable {A : Type} [Fintype A] {L : UE.Dist A} {U : A → UE.Dist V}
  {D' R' : UE.Dist (Row V k)}

def pooled (R : UE.Dist (Row V k)) (m : ℕ) (F : Board V) :=
  (iid R m).E fun x => peak (grant F inside x)

theorem pooled_zero (R : UE.Dist (Row V k)) (F : Board V) :
    pooled R 0 F = peak F := by rw [pooled,iid_zero,grant_zero]

theorem pooled_succ (R : UE.Dist (Row V k)) (m : ℕ) (F : Board V) :
    pooled R (m+1) F = R.E fun u => pooled R m (F+inside u) := by
  simp only [pooled,iid_succ,grant_cons,grant_add]

theorem pooled_add (R : UE.Dist (Row V k)) (m l : ℕ) (F : Board V) :
    pooled R (m+l) F = (iid R m).E fun x => pooled R l (grant F inside x) := by
  induction m generalizing F with
  | zero => rw [Nat.zero_add,iid_zero,grant_zero]
  | succ m ih =>
    rw [Nat.succ_add,pooled_succ,iid_succ]
    simp only [ih,grant_cons,grant_add]

def Dominates (D' R : UE.Dist (Row V k)) (ε : ℝ) :=
  ∀ S : Finset V, R.E (fun u => inside u S) ≤ D'.E (fun u => inside u S) + ε

theorem Dominates.compare (h : Dominates D' R ε) (hf : Legal F) (m : ℕ) :
    pooled R m F ≤ pooled D' m F + m*ε := by
  induction m generalizing F with
  | zero => simp [pooled_zero]
  | succ m ih =>
    rw [pooled_succ,pooled_succ]
    refine (R.mono (fun u => ih (hf.add (inside_gain u).legal))).trans ?_
    rw [R.add,R.const,Nat.cast_succ,add_mul,one_mul,add_comm ((m:ℝ)*ε),← add_assoc]
    refine add_le_add_left ?_ _
    unfold pooled
    rw [R.swap,D'.swap,← (iid D' m).const ε,← Dist.add]
    apply Dist.mono
    intro x
    simp only [grant_add,(hf.grant inside_gain x).step (inside_gain _),Dist.add,Dist.const]
    linarith only [h (topSet (grant F inside x))]

def coalition (L : UE.Dist A) (U : A → UE.Dist V) (k : ℕ) :
    UE.Dist (Row V k) :=
  ⟨fun u => L.E fun a => iid (U a) k u,
    fun u => L.nonneg fun a => (iid (U a) k).nn u,by
    rw [← L.sum univ (fun a u => iid (U a) k u)]
    simp only [Dist.one,Dist.const]⟩

omit [DecidableEq V] in
theorem coalition_E (L : UE.Dist A) (U : A → UE.Dist V) (k : ℕ) (f) :
    (coalition L U k).E f = L.E fun a => (iid (U a) k).E f := by
  change (∑ u, (L.E fun a => iid (U a) k u)*f u) = _
  unfold UE.Dist.E
  simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact sum_comm

theorem coalition_inside (L : UE.Dist A) (U : A → UE.Dist V) (k : ℕ) (S : Finset V) :
    (coalition L U k).E (fun u => inside u S) = L.E fun a => rateIn (U a) S ^ k := by
  rw [coalition_E]
  simp only [inside_E]

end
end UE

