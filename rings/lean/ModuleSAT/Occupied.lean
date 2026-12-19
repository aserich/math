module
public import ModuleSAT.Least

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  {p q : Dist X} {r : Dist Y} {a b c s t u ε δ : ℝ} {n m k l d j : ℕ}

theorem iid_subset (p : Dist X) (F : X → Prop) (S : Finset (Fin m)) :
    chance (iid p m) (fun v => ∀ i ∈ S, F (v i)) = chance p F ^ S.card := by
  induction S using Finset.induction_on with
  | empty => simp [chance,mask]
  | @insert e S he ih =>
    rw [card_insert_of_notMem he,pow_succ,← ih,chance,iid_refresh _ e]
    unfold chance
    rw [← Dist.right]
    refine Dist.eq _ fun v => ?_
    have hh (x : X) : (∀ i ∈ insert e S, F (Function.update v e x i)) ↔
        (∀ i ∈ S, F (v i)) ∧ F x := by
      rw [forall_mem_insert,Function.update_self,and_comm]
      exact and_congr_left' (forall_congr' fun i => forall_congr' fun hi =>
        by rw [Function.update_of_ne (show i ≠ e from fun h => he (h ▸ hi))])
    simp only [hh,mask_and,Dist.left]

theorem uniform_set [NeZero n] (V : Finset (Fin n)) :
    chance (uni n) (· ∈ V) = V.card / (n:ℝ) := by
  simp only [chance,uni,Dist.uniform_E,Fintype.card_fin,mask_def,← sum_filter]
  simp

/-- Every variable touched by a stopping set occurs in at least two slots. -/
theorem stop_size {v : Fin m → Fin k → Fin n} {S : Finset (Fin m)}
    (hs : Stop v (· ∈ S)) :
    #((S ×ˢ univ).image (fun i => v i.1 i.2)) ≤ k * S.card / 2 := by
  let f : Fin m × Fin k → Fin n := fun i => v i.1 i.2
  have he := mul_card_image_le_card_of_maps_to (f := f) (s := S ×ˢ univ)
    (t := (S ×ˢ univ).image f) (fun _ h => mem_image_of_mem f h) 2
  rw [Nat.le_div_iff_mul_le (by norm_num),Nat.mul_comm,Nat.mul_comm k]
  rw [card_product,card_univ,Fintype.card_fin] at he
  apply he
  intro b hb
  obtain ⟨⟨e,j⟩,hj,rfl⟩ := mem_image.mp hb
  obtain ⟨i,l,hi,hl,hn⟩ := hs e (mem_product.mp hj).1 j
  exact one_lt_card.mpr ⟨(i,l),mem_filter.mpr ⟨mem_product.mpr ⟨hi,mem_univ _⟩,hl⟩,
    (e,j),mem_filter.mpr ⟨hj,rfl⟩,fun h => hn.elim (fun h' => h' (congrArg Prod.fst h))
      (fun h' => h' (congrArg Prod.snd h))⟩

theorem small_cover {v : Fin m → Fin k → Fin n} {S : Finset (Fin m)}
    (hs : Stop v (· ∈ S)) (hn : k * S.card / 2 ≤ n) :
    ∃ V ∈ powersetCard (k * S.card / 2) (univ : Finset (Fin n)),
      ∀ e ∈ S, ∀ i, v e i ∈ V := by
  obtain ⟨V,h,hV,hc⟩ := exists_subsuperset_card_eq (subset_univ _) (stop_size hs)
    (by simpa using hn)
  exact ⟨V,mem_powersetCard.mpr ⟨hV,hc⟩,fun e he i => h
    (mem_image.mpr ⟨(e,i),mem_product.mpr ⟨he,mem_univ _⟩,rfl⟩)⟩

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {L M : Kernel G n} {P Q : Ensemble G n} {R : Row G F k n} {v : Fin k → Fin n} {p : Fin n} {u : List (AddSubgroup G)}
  {Z Z' : Batch G F k n m} {M' N' D' : ℕ → ℕ} {H J : AddSubgroup F}

variable [NeZero n]

theorem covered (w : Marks G F k) (S : Finset (Fin m)) (V : Finset (Fin n)) :
    chance (draws w n m) (fun Z => ∀ e ∈ S, ∀ i, (Z e).2 i ∈ V) =
      (V.card / (n:ℝ)) ^ (k * S.card) := by
  rw [draws,iid_subset _ (fun r : Row G F k n => ∀ i, r.2 i ∈ V),pow_mul]
  have he : chance (rowLaw w n) (fun r => ∀ i, r.2 i ∈ V) =
      chance (iid (uni n) k) (fun v => ∀ i, v i ∈ V) := by
    simp [chance,rowLaw,Dist.prod_E]
  rw [he,iid_every,uniform_set]


def SmallSet (s : ℕ) (Z : Batch G F k n m) :=
  ∃ S : Finset (Fin m), S.card = s ∧ Stop (fun e => (Z e).2) (· ∈ S)

theorem subset_count (w : Marks G F k) (S : Finset (Fin m)) (hv : k * S.card / 2 ≤ n) :
    chance (draws w n m) (fun Z => Stop (fun e => (Z e).2) (· ∈ S)) ≤
      (n.choose (k*S.card/2):ℝ) * ((k*S.card/2:ℕ) / (n:ℝ)) ^ (k * S.card) := by
  let r := k*S.card/2
  let B := powersetCard r (univ : Finset (Fin n))
  refine le_trans (chance_boole _ B (fun V Z => ∀ e ∈ S, ∀ i, (Z e).2 i ∈ V)
    (fun _ hz => small_cover hz hv)) ?_
  have he (V : Finset (Fin n)) (hV : V ∈ B) :
      chance (draws w n m) (fun Z => ∀ e ∈ S, ∀ i, (Z e).2 i ∈ V) =
      (r / (n:ℝ)) ^ (k*S.card) := by rw [covered,(mem_powersetCard.mp hV).2]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin]

theorem stop_count (w : Marks G F k) (m : ℕ) (hv : k * j / 2 ≤ n) :
    chance (draws w n m) (SmallSet j) ≤ m.choose j *
      ((n.choose (k*j/2):ℝ) * ((k*j/2:ℕ) / (n:ℝ)) ^ (k * j)) := by
  let B := powersetCard j (univ : Finset (Fin m))
  refine le_trans (chance_boole _ B (fun S Z => Stop (fun e => (Z e).2) (· ∈ S)) ?_) ?_
  · rintro _ ⟨S,hS,he⟩
    exact ⟨S,mem_powersetCard.mpr ⟨subset_univ _,hS⟩,he⟩
  have he := sum_le_card_nsmul B (fun S => chance (draws w n m)
    (fun Z => Stop (fun e => (Z e).2) (· ∈ S))) ((n.choose (k*j/2):ℝ) *
    ((k*j/2:ℕ) / (n:ℝ)) ^ (k * j)) (fun S hS => by
      have hh := (mem_powersetCard.mp hS).2
      simpa only [hh] using subset_count w S (hh.symm ▸ hv))
  simpa only [B,nsmul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin] using he

end
end ModuleSAT

