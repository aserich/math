module
public import Cycles.Ising

@[expose] public section
namespace Cycles.Ising
noncomputable section
open Finset Real Graph
open scoped Classical

variable (M : Model) (G : Graph)

abbrev Factor := G.V ⊕ Bool × G.E

def src : Factor G → G.V
  | .inl v => v
  | .inr (false,e) => G.left e
  | .inr (true,e) => G.right e

def dst : Factor G → G.V
  | .inl v => v
  | .inr (false,e) => G.right e
  | .inr (true,e) => G.left e

def diag : Factor G → Bool
  | .inl _ => true
  | .inr _ => false

def table (flag : Bool) : Interaction 1 where
  arity := 2
  pos := by decide
  φ x := if flag then M.h * sign (x 0) else bond M (x 0) (x 1) / 2

/-- Both orientations with half the weight avoid any orientation marks
in the local limit. A diagonal factor contributes just the unary field. -/
abbrev system : System 1 where
  V := G.V
  A := Factor G
  mark a := table M (diag G a)
  slot a k := if k.val = 0 then src G a else dst G a

theorem energy_eq (σ : G.V → Spin 1) : (system M G).energy σ = energy M G σ := by
  let t := (system M G).term σ
  change (∑ a : G.V ⊕ Bool × G.E, t a) = _
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,← sum_add_distrib]
  unfold energy
  congr 1
  refine sum_congr rfl fun e _ => ?_
  change bond M (σ (G.right e)) (σ (G.left e)) / 2 +
    bond M (σ (G.left e)) (σ (G.right e)) / 2 = _
  rw [bond_symm M,add_halves]

theorem pressure_eq : (system M G).P = pressure M G := by
  unfold System.P pressure
  rw [show (system M G).energy = energy M G from funext (energy_eq M G)]

theorem table_super (h : 0 ≤ M.β) (flag : Bool) : Attractive (table M flag).φ := by
  intro x y
  change Fin 2 → Spin 1 at x y
  cases flag
  · change bond M (x 0) (x 1) /2 + bond M (y 0) (y 1) /2 ≤
      bond M (x 0 ⊔ y 0) (x 1 ⊔ y 1) /2 + bond M (x 0 ⊓ y 0) (x 1 ⊓ y 1) /2
    rw [← add_div,← add_div]
    exact div_le_div_of_nonneg_right (bond_super M h ..) (by norm_num)
  change M.h * sign (x 0) + M.h * sign (y 0) ≤
    M.h * sign (x 0 ⊔ y 0) + M.h * sign (x 0 ⊓ y 0)
  rcases le_total (x 0) (y 0) with he|he
  · rw [sup_eq_right.mpr he,inf_eq_left.mpr he,add_comm]
  rw [sup_eq_left.mpr he,inf_eq_right.mpr he]

theorem table_bound (flag : Bool) (x : Fin (table M flag).arity → Spin 1) :
    |(table M flag).φ x| ≤ |M.h| + bound M := by
  change Fin 2 → Spin 1 at x
  have hn : 0 ≤ bound M := by unfold bound; positivity
  cases flag
  · change |bond M (x 0) (x 1) / 2| ≤ _
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [bond_bound M (x 0) (x 1),abs_nonneg M.h,hn]
  change |M.h * sign (x 0)| ≤ _
  rw [abs_mul,abs_sign,mul_one]
  exact le_add_of_nonneg_right hn

theorem incident (v : G.V) (a : Factor G) :
    a ∈ (system M G).net.incident v ↔ src G a = v ∨ dst G a = v := by
  rw [Network.mem_incident]
  constructor
  · rintro ⟨p,h,h'⟩
    change (if p = 0 then src G a else dst G a) = v at h'
    split at h' <;> simp [h']
  rintro (h|h)
  · exact ⟨0,show 0 < 2 by decide,h⟩
  exact ⟨1,show 1 < 2 by decide,h⟩

theorem adm {d : ℕ} (h : 0 ≤ M.β) (hd : G.bounded d) :
    (system M G).Admissible (2*d+2) (|M.h| + bound M) := by
  refine ⟨?_,fun _ => show 2 ≤ 2*d+2 by omega,fun _ => table_bound M _,fun _ => table_super M h _⟩
  intro v
  let T := (univ (α := Bool) ×ˢ G.star v).image (Sum.inr (α := G.V))
  have ht : T.card ≤ 2*d := by
    refine card_image_le.trans ?_
    rw [card_product,card_univ,Fintype.card_bool]
    exact Nat.mul_le_mul_left _ (hd v)
  have hs : (system M G).net.incident v ⊆ insert (.inl v) T := by
    rintro (w|⟨c,e⟩) ha
    · have hw : w = v ∨ w = v := (incident M G v _).mp ha
      rw [or_self] at hw
      exact mem_insert.mpr (Or.inl (congrArg Sum.inl hw))
    have he : e ∈ G.star v := by
      rw [star_iff]
      cases c
      · exact (incident M G v _).mp ha
      exact ((incident M G v _).mp ha).symm
    exact mem_insert_of_mem (mem_image_of_mem _ (mem_product.mpr ⟨mem_univ _,he⟩))
  exact (card_le_card hs).trans ((card_insert_le ..).trans (by omega))

theorem two_tables (Gs : ℕ → Graph) : System.FiniteTables (fun j => system M (Gs j)) :=
  ⟨univ.image (table M),fun _ _ => mem_image_of_mem _ (mem_univ _)⟩

end
end Cycles.Ising
