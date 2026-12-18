module
public import Erasure.Touch

@[expose] public section
namespace OnePool.Erasure
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section
variable {n u : ℕ} {σ : Matching n 6} {x : Words n 2} {s : Mask n 2}
    {V : Finset (Fin n × Fin 2)} {T : Finset (Fin n)}
open scoped Classical

theorem twice (hx : x ∈ solutions bits36 checks σ) :
    2 * (target σ (support x)).card ≤ 3*(support x).card := by
  let V := touches (support x)
  let f := fun i => (σ.symm i).1
  let T := V.image f
  have he := sum_fiberwise_of_maps_to (s := V) (t := T) (g := f)
    (fun _ hz => mem_image_of_mem _ hz) (fun _ => (1:ℕ))
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] at he
  rw [← touches_card,← he,mul_comm,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun r hr => ?_
  obtain ⟨i,hi,hu⟩ := mem_image.mp hr
  obtain ⟨j,hj,hij,hf⟩ := another hx i hi
  exact one_lt_card.mpr ⟨j,mem_filter.mpr ⟨hj,hf.trans hu⟩,i,mem_filter.mpr ⟨hi,hu⟩,hij⟩

def possible (n u : ℕ) (σ : Matching n 6) :=
  ∃ x ∈ solutions bits36 checks σ, (support x).card = u

def smallRange (n u : ℕ) := 0 < u ∧ 2*u ≤ n

theorem witness (hu : smallRange n u) (hp : possible n u σ) :
    ∃ V ∈ powersetCard u (univ : Finset (Fin n × Fin 2)),
      ∃ T ∈ powersetCard (3*u/2) (univ : Finset (Fin n)),
        fits (touches V) (T ×ˢ univ) σ := by
  obtain ⟨x,hx,he⟩ := hp
  have hh := twice hx
  rw [he] at hh
  have hs : 3*u/2 ≤ (univ : Finset (Fin n)).card := by
    rw [card_univ,Fintype.card_fin];have := hu.2;omega
  obtain ⟨T,ht,h₁,h₂⟩ := exists_subsuperset_card_eq (subset_univ (target σ (support x)))
    (by omega : (target σ (support x)).card ≤ 3*u/2) hs
  exact ⟨support x,mem_powersetCard.mpr ⟨subset_univ _,he⟩,T,mem_powersetCard.mpr ⟨h₁,h₂⟩,
    fun i hi => mem_product.mpr ⟨ht (mem_image_of_mem _ hi),mem_univ _⟩⟩

theorem confined (hu : smallRange n u) (hv : V.card = u) (ht : T.card = 3*u/2) :
    chance (fits (touches V) (T ×ˢ univ)) ≤ (3*(u:ℝ)/n)^(3*u) := by
  have ha : (touches V).card = 3*u := (touches_card V).trans (congrArg (3*·) hv)
  have hc : 3*n ≤ (touches V)ᶜ.card := by
    rw [card_compl,ha,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    have := hu.2;omega
  have hb : (T ×ˢ (univ : Finset (Fin 6))).card ≤ 9*u := by
    rw [card_product,ht,card_univ,Fintype.card_fin];omega
  have hn : 0 < n := by obtain ⟨_,_⟩ := hu;omega
  rw [← ha]
  apply many _ _ (by positivity) _ (card_pos.mp (lt_of_lt_of_le (by omega) hc))
  refine le_trans (Nat.cast_le.mpr hb) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) (by positivity))
  push_cast
  field_simp
  norm_num
  linarith

theorem first_estimate (hu : smallRange n u) :
    chance (possible n u) ≤ ((n*2).choose u:ℝ) * (n.choose (3*u/2):ℝ) *
      (3*(u:ℝ)/n)^(3*u) := by
  let I := powersetCard u (univ : Finset (Fin n × Fin 2))
  let J := powersetCard (3*u/2) (univ : Finset (Fin n))
  let G := fun (V : Finset (Fin n × Fin 2)) T => fits (touches V) (T ×ˢ (univ : Finset (Fin 6)))
  refine (union_bound I (fun V σ => ∃ T ∈ J, G V T σ) (fun σ => witness hu)).trans ?_
  have he : (∑ _V ∈ I, ∑ _T ∈ J, (3*(u:ℝ)/n)^(3*u)) =
      ((n*2).choose u:ℝ) * (n.choose (3*u/2):ℝ) * (3*(u:ℝ)/n)^(3*u) := by
    simp [I,J,card_powersetCard,mul_assoc]
  rw [← he]
  refine sum_le_sum fun V hV => (union_bound J (G V) fun _ h => h).trans ?_
  exact sum_le_sum fun T hT => confined hu (mem_powersetCard.mp hV).2 (mem_powersetCard.mp hT).2


end
end OnePool.Erasure
