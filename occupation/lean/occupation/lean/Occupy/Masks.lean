module
public import Occupy.Shell
public import Occupy.Word

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}
variable {A : Batch r s d}

abbrev Ports (n d : ℕ) := Fin n × Fin d
abbrev Wire (A : Batch r s d) := Ports A.n d ≃ Ports A.m (r+s)
abbrev Mask (m k : ℕ) := Fin m → Fin k → Bool

def row (d : ℕ) (x : Fin n → Bool) : Ports n d → Bool := fun i => x i.1
def col (u : Mask m k) : Ports m k → Bool := fun i => u i.1 i.2
def masks (r s m : ℕ) := Fintype.piFinset
  (fun _ : Fin m => bits (Fin (r+s)) r)

@[simp] theorem in_masks {u : Mask m (r+s)} :
    u ∈ masks r s m ↔ ∀ i, pop (u i) true = r := by simp [masks]
theorem masks_card (r s m : ℕ) : (masks r s m).card = ((r+s).choose r)^m := by
  simp [masks,bits_card]

theorem port_sum (d k : ℕ) : (∑ _ : Fin d, k) = d*k := by simp

theorem row_pop (d : ℕ) (x : Fin n → Bool) (c : Bool) :
    pop (row d x) c = d * pop x c := by
  simp only [pop_sum,row,Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro i _
  exact port_sum d (if x i = c then 1 else 0)
theorem row_off (d : ℕ) (x y : Fin n → Bool) :
    off (row d x) (row d y) = d * off x y := by
  simp only [off,pop_sum,row,Fintype.sum_prod_type,pair,mul_sum]
  apply sum_congr rfl
  intro i _
  exact port_sum d (if (x i,y i) = (true,false) then 1 else 0)

theorem col_pop (u : Mask m k) (c : Bool) :
    pop (col u) c = ∑ i, pop (u i) c := by
  simp only [pop_sum,col,Fintype.sum_prod_type]
  rfl
theorem col_off (u v : Mask m k) :
    off (col u) (col v) = ∑ i, off (u i) (v i) := by
  simp only [off,pop_sum,col,Fintype.sum_prod_type,pair]
  rfl

theorem mask_pop {u : Mask m (r+s)} (hu : u ∈ masks r s m) :
    pop (col u) true = m*r := by
  simp [col_pop,in_masks.mp hu]

theorem mask_shell {u : Mask m (r+s)} (hu : u ∈ masks r s m) (j : ℕ) :
    ((masks r s m).filter (fun v => off (col u) (col v) = j)).card =
    coeff r s m j := by
  let T (f : Word r m) := Fintype.piFinset (fun i => shell (u i) r (f i).val)
  have he (f : Word r m) (v : Mask m (r+s)) :
      v ∈ T f ↔ v ∈ masks r s m ∧ ∀ i, off (u i) (v i) = (f i).val := by
    simp [T,forall_and]
  have hc (f : Word r m) : (T f).card = raw s f := by
    rw [Fintype.card_piFinset]
    exact prod_congr rfl fun i _ => shell_card (Fintype.card_fin _) (in_masks.mp hu i) _
  let M := univ.filter (fun f : Word r m => count f = j)
  have dis : (↑M : Set (Word r m)).PairwiseDisjoint T := by
    intro f _ g _ h
    exact disjoint_left.mpr fun v hf hg => h (funext fun i => Fin.ext
      (((he f v).mp hf).2 i |>.symm.trans (((he g v).mp hg).2 i)))
  have eq : (masks r s m).filter (fun v => off (col u) (col v) = j) = M.biUnion T := by
    ext v
    rw [mem_filter,mem_biUnion]
    constructor
    · rintro ⟨hv,h⟩
      let f : Word r m := fun i => ⟨off (u i) (v i), Nat.lt_succ_of_le
        (off_le (Fintype.card_fin (r+s)) (in_masks.mp hu i) (in_masks.mp hv i)).1⟩
      rw [col_off] at h
      exact ⟨f,mem_filter.mpr ⟨mem_univ _,h⟩,(he f v).mpr ⟨hv,fun _ => rfl⟩⟩
    · rintro ⟨f,hf,h⟩
      obtain ⟨hv,h⟩ := (he _ _).mp h
      rw [col_off]
      simp_rw [h]
      exact ⟨hv,(mem_filter.mp hf).2⟩
  rw [eq,card_biUnion dis]
  simp_rw [hc]
  rfl
end
end Occupy
