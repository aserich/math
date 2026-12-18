module
public import UE.Bundle

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
  {k n m l j h D : ℕ} {a b c t r p s ε δ : ℝ}
variable {F G : Board V} {S T : Finset V}
variable {P : UE.Dist V} {R : UE.Dist (Row V k)}
  {x : Table V m k} {y : Config V j}

def rateIn (P : UE.Dist V) (S : Finset V) := P.E fun u => token u S

theorem rate_mem (P : UE.Dist V) (S : Finset V) : rateIn P S ∈ Set.Icc (0:ℝ) 1 :=
  P.bounds fun u => (token_gain u).bounds _

theorem rate_mono (P : UE.Dist V) (hs : S ⊆ T) : rateIn P S ≤ rateIn P T :=
  P.mono fun u => (token_gain u).mono hs

theorem mass_unif [Nonempty V] (S : Finset V) :
    rateIn (UE.Dist.uniform V) S = S.card / (Fintype.card V : ℝ) := by
  rw [rateIn,Dist.uniform_E]
  congr 1
  simp [token]

omit [DecidableEq V] in
theorem iid_mult (P : UE.Dist V) (f : V → ℝ) (k : ℕ) :
    (iid P k).E (fun y => ∏ i, f (y i)) = P.E f ^ k := by
  change (∑ y : Row V k, (∏ i, P (y i)) * ∏ i, f (y i)) = _
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (v : V) => P v * f v)]
  simp [Dist.E]

omit [Fintype V] in
theorem inside_product (y : Row V k) (S : Finset V) :
    inside y S = ∏ i, token (y i) S := by
  unfold inside
  split
  next h => simp [token,h]
  next h =>
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact (prod_eq_zero (mem_univ i) (by simp [token,hi])).symm

theorem inside_E (P : UE.Dist V) (S : Finset V) (k : ℕ) :
    (iid P k).E (fun y => inside y S) = rateIn P S ^ k := by
  simp_rw [inside_product]
  exact iid_mult P (fun u => token u S) k

def block (x : Table V m k) (y : Config V j) :=
  grant (grant (debit V 1) inside x) token y

omit [Fintype V] in
theorem block_ok (x : Table V m k) (y : Config V j) : Legal (block x y) :=
  (legal_debit.grant inside_gain x).grant token_gain y

omit [Fintype V] in
theorem block_edge (x : Table V m k) (y : Config V j) (u : Row V k) :
    block (Fin.cons u x : Table V (m+1) k) y = block x y + inside u := by
  rw [block,grant_cons,grant_add]
  rfl

omit [Fintype V] in
theorem block_unary (x : Table V m k) (y : Config V j) (v : V) :
    block x (Fin.cons v y : Config V (j+1)) = block x y + token v := by
  rw [block,grant_cons]
  rfl

def volume (P : UE.Dist V) (k m j : ℕ) :=
  (iid (iid P k) m).E fun x => (iid P j).E fun y => peak (block x y)

theorem volume_zero (P : UE.Dist V) (k m : ℕ) :
    volume P k m 0 = (iid (iid P k) m).E (hall 1) := by
  simp only [volume,block,iid_zero,grant_zero]
  rfl

def share (P : UE.Dist V) (x : Table V m k) (y : Config V j) :=
  rateIn P (topSet (block x y))

theorem volume_edge (P : UE.Dist V) (k m j : ℕ) :
    volume P k (m+1) j - volume P k m j =
     (iid (iid P k) m).E fun x => (iid P j).E fun y => share P x y ^ k := by
  unfold volume
  rw [iid_succ,Dist.swap]
  simp only [← Dist.sub]
  apply Dist.eq
  intro x
  rw [Dist.swap]
  simp only [← Dist.sub]
  apply Dist.eq
  intro y
  simp only [block_edge,(block_ok x y).step (inside_gain _),Dist.add,Dist.const,
    add_sub_cancel_left,inside_E,share]

theorem volume_unary (P : UE.Dist V) (k m j : ℕ) :
    volume P k m (j+1) - volume P k m j =
     (iid (iid P k) m).E fun x => (iid P j).E fun y => share P x y := by
  unfold volume
  rw [← Dist.sub]
  apply Dist.eq
  intro x
  rw [iid_succ,Dist.swap,← Dist.sub]
  apply Dist.eq
  intro y
  simp only [block_unary,(block_ok x y).step (token_gain _),Dist.add,Dist.const,
    add_sub_cancel_left,share,rateIn]

end
end UE

