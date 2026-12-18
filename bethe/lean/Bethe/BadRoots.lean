module
public import Bethe.Switch

@[expose] public section
namespace Bethe.Graph
noncomputable section
open Finset Real
open scoped Classical

variable {G : Graph} {A B F : Finset G.E} {e f : G.E} {v u z : G.V}
  {S T : Finset G.V} {r s d g : ℕ}

def excess (G : Graph) (S : Finset G.V) : ℝ :=
  if S.card ≤ (G.inner S).card then 1 else 0

def witnesses (G : Graph) (k : ℕ) := ∑ S ∈ powersetCard k (univ : Finset G.V), G.excess S

theorem cover_bad (hd : G.bounded d) (r : ℕ) :
    G.badN r ≤ ∑ k ∈ range ((d+1)^r+1), (k:ℝ) * ((d:ℝ)+1)^r * G.witnesses k := by
  let N := (d+1)^r
  let U (S : Finset G.V) := if S.card ≤ (G.inner S).card then S.biUnion (fun v => G.ball v r) else ∅
  let L (k : ℕ) := powersetCard k (univ : Finset G.V)
  have hb : G.bad r ⊆ (range (N+1)).biUnion (fun k => (L k).biUnion U) := by
    intro v hv
    have h : ¬ G.Forest (G.ball v r) := mem_bad.mp hv
    unfold Forest at h
    push Not at h
    obtain ⟨S,hS,hn,ht⟩ := h
    obtain ⟨z,hz⟩ := hn
    have hc := (card_le_card hS).trans (ball_bound hd v r)
    refine mem_biUnion.mpr ⟨S.card,mem_range.mpr (Nat.lt_succ_of_le hc),
      mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,?_⟩⟩
    unfold U; rw [ite_eq_left ht]
    exact mem_biUnion.mpr ⟨z,hz,mem_ball.mpr (close_symm (mem_ball.mp (hS hz)))⟩
  have ha : (G.bad r).card ≤ ∑ k ∈ range (N+1), ∑ S ∈ L k, (U S).card :=
    (card_le_card hb).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le))
  unfold badN
  refine (Nat.cast_le.mpr ha).trans ?_
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro k _
  rw [Nat.cast_sum,witnesses,Finset.mul_sum]
  apply sum_le_sum
  intro S hS
  have hs := (mem_powersetCard.mp hS).2
  unfold U excess
  split
  · rw [mul_one,← hs]
    have ht : (S.biUnion fun v => G.ball v r).card ≤ S.card * (d+1)^r :=
      card_biUnion_le.trans ((sum_le_sum fun v _ => ball_bound hd v r).trans_eq
        (by rw [sum_const,smul_eq_mul]))
    exact_mod_cast ht
  simp

variable {m k : ℕ} [NeZero m]

def source (G : Graph) (S : Finset (G.V × Fin m)) := univ (α:=G.E) ×ˢ S.image Prod.snd

theorem excess_le_hits (σ : G.Sheets m) (S : Finset (G.V × Fin m)) (hs : S.card = k) :
    (G.lift σ).excess S ≤
      ∑ D ∈ powersetCard k (G.source S), Switch.hit D (S.image Prod.snd) σ := by
  unfold excess
  split
  next h =>
    obtain ⟨D,hd,hk⟩ := exists_subset_card_eq (hs ▸ h : k ≤ ((G.lift σ).inner S).card)
    have hD : D ∈ powersetCard k (G.source S) := mem_powersetCard.mpr ⟨fun z hz =>
      mem_product.mpr ⟨mem_univ _,mem_image.mpr ⟨_,(mem_inner.mp (hd hz)).1,rfl⟩⟩,hk⟩
    have he : Switch.allHit D (S.image Prod.snd) σ :=
      fun z hz => mem_image.mpr ⟨_,(mem_inner.mp (hd hz)).2,rfl⟩
    exact (show (1:ℝ) = Switch.hit D _ σ from (ite_eq_left he).symm).trans_le
      (single_le_sum (f:=fun D => Switch.hit D (S.image Prod.snd) σ) (fun _ _ => Switch.nonneg _ _ _) hD)
  exact sum_nonneg fun _ _ => Switch.nonneg _ _ _

theorem mean_excess (hm : 2*k ≤ m) (S : Finset (G.V × Fin m)) (hs : S.card = k) :
    (Dist.uniform (G.Sheets m)).E (fun σ => (G.lift σ).excess S) ≤
    (G.m * k)^k * (2*k/(m:ℝ))^k := by
  have ht : (S.image Prod.snd).card ≤ k := card_image_le.trans_eq hs
  have hD : (powersetCard k (G.source S)).card ≤ (Fintype.card G.E * k)^k := by
    rw [card_powersetCard,source,card_product,card_univ]
    exact (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ht) _)
  refine ((Dist.uniform (G.Sheets m)).mono (fun σ => excess_le_hits σ S hs)).trans ?_
  rw [Dist.sum]
  apply le_trans (b:=∑ _D ∈ powersetCard k (G.source S), (2*k/(m:ℝ))^k)
  · refine sum_le_sum fun D h => ?_
    have he := (mem_powersetCard.mp h).2
    exact (Switch.probability hm (D:=D) he.le ht).trans_eq (by rw [he])
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by unfold Graph.m;exact_mod_cast hD) (by positivity)

def witness_bound (G : Graph) (k : ℕ) := (G.n * (G.m * k) * (2*k)) ^ k

theorem mean_witnesses (hm : 2*k ≤ m) (G : Graph) :
    (Dist.uniform (G.Sheets m)).E (fun σ => (G.lift σ).witnesses k) ≤ G.witness_bound k := by
  let T := powersetCard k (univ : Finset (G.V × Fin m))
  have ht : T.card ≤ (Fintype.card G.V * m) ^ k := by
    unfold T; rw [card_powersetCard,card_univ,Fintype.card_prod,Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  refine ((Dist.uniform (G.Sheets m)).sum T (fun σ S => (G.lift σ).excess S)).trans_le ?_
  apply le_trans (b:=∑ _S ∈ T, (G.m * k)^k * (2*k/(m:ℝ))^k)
  · exact sum_le_sum fun S hS => mean_excess hm S (mem_powersetCard.mp hS).2
  rw [sum_const,nsmul_eq_mul]
  have hc : (T.card:ℝ) ≤ (G.n*m)^k := by unfold n; exact_mod_cast ht
  apply le_trans (mul_le_mul_of_nonneg_right hc (by unfold Graph.m;positivity))
  rw [← mul_pow,← mul_pow,witness_bound]
  apply le_of_eq; congr 1
  have hn : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  field_simp

def bad_bound (G : Graph) (d r : ℕ) :=
  ∑ k ∈ range ((d+1)^r+1), (k:ℝ) * ((d:ℝ)+1)^r * G.witness_bound k

/-- Uniform random permutations, independently for each base edge. At each
fixed radius the expected *number* of exceptional roots stays bounded. -/
theorem mean_bad (hd : G.bounded d) (hm : 2*(d+1)^r ≤ m) :
    (Dist.uniform (G.Sheets m)).E (fun σ => (G.lift σ).badN r) ≤ G.bad_bound d r := by
  refine ((Dist.uniform (G.Sheets m)).mono (fun σ => cover_bad (lift_bounded σ hd) r)).trans ?_
  rw [Dist.sum,bad_bound]
  apply sum_le_sum
  intro k hk
  rw [Dist.left]
  exact mul_le_mul_of_nonneg_left (mean_witnesses
    ((Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (mem_range.mp hk))).trans hm) _) (by positivity)

end
end Bethe.Graph
