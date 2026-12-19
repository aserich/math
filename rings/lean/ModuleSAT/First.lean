module
public import ModuleSAT.DualCriterion

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F : Type} [AddCommGroup G] [AddCommGroup F] [Fintype G] [Fintype F]
  {p : Dist (G →+ F)} {q : Dist F} {N k n m h l j : ℕ} [NeZero N]
  {χ : F →+ ZMod N} {d e : G →+ ZMod N} {y z u : ZMod N}
  {a : Mark G F k} {b : F} {D : Fin k → G →+ ZMod N}
  {W : Fin k → ZMod N} {M : Fin k → ℕ} {i : Fin k}

def modulus (G F : Type) [Fintype G] [Fintype F] := Fintype.card G * Fintype.card F

instance (G F : Type) [Fintype G] [Fintype F] [Nonempty G] [Nonempty F] : NeZero (modulus G F) :=
  ⟨(Nat.mul_pos Fintype.card_pos Fintype.card_pos).ne'⟩

theorem input_period (F : Type) [Fintype F] (x : G) : modulus G F • x = 0 := by
  rw [modulus,Nat.mul_comm,mul_smul,card_nsmul_eq_zero,smul_zero]

theorem output_period (G : Type) [Fintype G] (x : F) : modulus G F • x = 0 := by
  rw [modulus,mul_smul,card_nsmul_eq_zero,smul_zero]

omit [NeZero N] in
theorem tree_size (h : TreeDP p q k N d y m l) : m+1 ≤ (k+1)^l := by
  induction h with
  | start => exact Nat.one_le_pow _ _ (by omega)
  | @link D W M h a b ha hb χ i hu he ih =>
    have hh := sum_le_card_nsmul univ (fun j => M j + 1) _ (fun j _ => ih j)
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_one,
      smul_eq_mul] at hh
    rw [pow_succ',add_mul,one_mul]
    have hh' : 0 < (k+1)^h := by positivity
    have := i.isLt
    omega

omit [NeZero N] in
theorem contradiction_pos (h : contradictionAt p q k N l) : 0 < l := by
  obtain ⟨y,hy,_,he⟩ := h
  by_contra! hh
  have he' := he.cost
  rw [Nat.eq_zero_of_le_zero hh] at he'
  have hu {d} {u} (hh : TreeDP p q k N d u 0 0) : u = 0 := by cases hh;rfl
  exact hy (hu he')

def detectable (p : Dist (G →+ F)) (q : Dist F) (k l : ℕ) :=
  ∃ y ≠ 0, TreeDP p q k (modulus G F) 0 y l (2 * Fintype.card G)

def First (p : Dist (G →+ F)) (q : Dist F) (k l : ℕ) :=
  detectable p q k l ∧ ∀ j < l, ¬detectable p q k j

theorem detect_minimal (hh : contradictionAt p q k (modulus G F) l)
    (hu : ∀ j < l, ¬contradictionAt p q k (modulus G F) j) : detectable p q k l := by
  obtain ⟨y,hy,he⟩ := hh
  exact ⟨y,hy,prune_height (input_period F) he ⟨0,hy,fun j hj u h =>
    Classical.byContradiction fun h' => hu _ hj ⟨u,h',h⟩⟩⟩

theorem detect_le (hh : contradictionAt p q k (modulus G F) l) :
    ∃ j ≤ l, detectable p q k j := by
  classical
  have hh' : ∃ j, contradictionAt p q k (modulus G F) j := ⟨l,hh⟩
  exact ⟨Nat.find hh',Nat.find_min' hh' hh,detect_minimal (Nat.find_spec hh')
    (fun _ => Nat.find_min hh')⟩

theorem first_iff (hk : 2 ≤ k) :
    (∃ l, First p q k l) ↔ ¬linearCase p q k := by
  classical
  rw [dual_exact p q (input_period F) (output_period G) hk,not_not]
  constructor
  · rintro ⟨l,⟨y,hy,hh⟩,_⟩
    exact ⟨l,y,hy,_,hh⟩
  rintro ⟨l,hl⟩
  obtain ⟨j,_,hj⟩ := detect_le hl
  have hh : ∃ l, detectable p q k l := ⟨_,hj⟩
  exact ⟨_,Nat.find_spec hh,fun _ => Nat.find_min hh⟩

theorem First.bounds (hh : First p q k l) :
    0 < l ∧ l < (k+1)^(2 * Fintype.card G) := by
  obtain ⟨y,hy,he⟩ := hh.1
  exact ⟨contradiction_pos (p := p) (q := q) (k := k) (N := modulus G F) ⟨y,hy,_,he⟩,
    tree_size he⟩

theorem First.minimal (hh : First p q k l)
    (he : contradictionAt p q k (modulus G F) j) : l ≤ j := by
  obtain ⟨a,ha,hd⟩ := detect_le he
  exact (le_of_not_gt (fun hl => hh.2 a hl hd)).trans ha

end
end ModuleSAT

