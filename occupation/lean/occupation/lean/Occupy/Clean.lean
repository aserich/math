module
public import Occupy.Almost

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {n d m k l h L M j : ℕ}
variable {T U V : Pattern n d m k} {a b : Edge n d m k}
variable {X : Rep n d m k l} {D : Rep n d m k h}
variable {C : Type} [Fintype C] [DecidableEq C] {f : Ports n d → C} {g : Ports m k → C}
variable {e : Ports n d ≃ Ports m k}
open scoped Classical

/-- Any present short cycle touching a marked vertex is already marked. -/
def Clean (L : ℕ) (T : Pattern n d m k) (e : Ports n d ≃ Ports m k) :=
  ∀ R ∈ short n d m k L, assigned R e → ¬apart R T → R ⊆ T

theorem clean_empty (L : ℕ) (e : Ports n d ≃ Ports m k) : Clean L ∅ e :=
  fun _ _ _ h => (h (apart_nil _).symm).elim

def candidates (l : ℕ) [NeZero l] (T : Pattern n d m k) :=
  (reps n d m k l).filter (fun X => ¬apart X.edges T ∧ X.out 0 ∉ T)

theorem dirty {e : Ports n d ≃ Ports m k} (h : ¬Clean L T e) :
    ∃ j ∈ range L, ∃ X ∈ candidates (j+1) T, assigned X.edges e := by
  unfold Clean at h
  push Not at h
  obtain ⟨U,hu,hp,ht,hn⟩ := h
  obtain ⟨hc,hl⟩ := in_short.mp hu
  obtain ⟨a,ha,ha'⟩ := not_subset.mp hn
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hc.pos.ne'
  rw [hj] at hc hl
  obtain ⟨X,hx,rfl⟩ := hc.rep
  obtain ⟨Y,hy,he,ha⟩ := hx.orient ha
  exact ⟨j,mem_range.mpr hl,Y,mem_filter.mpr ⟨in_reps.mpr hy,he.symm ▸ ht,by rwa [ha]⟩,
    he.symm ▸ hp⟩

theorem almost_count [NeZero l] (e : Ports n d ≃ Ports m k) (ht : T.card ≤ M) :
    ((candidates l T).filter (fun X => assigned (hole X) e)).card ≤ codeBound d k M l := by
  refine le_trans (b:=Fintype.card (Code T l)) ?_ (code_card ht)
  rw [← card_univ]
  refine card_le_card_of_injOn (Rep.code T) (fun _ _ => mem_univ _) ?_
  intro X hx Y hy h
  obtain ⟨hx,gx⟩ := mem_filter.mp hx
  obtain ⟨hy,gy⟩ := mem_filter.mp hy
  exact code_inj (in_reps.mp (mem_filter.mp hx).1) (in_reps.mp (mem_filter.mp hy).1)
    gx gy (mem_filter.mp hx).2.1 h

omit [Fintype C] in
theorem missing_sum [NeZero l] (f : Ports n d → C) (g : Ports m k → C) (ht : T.card ≤ M) :
    ∑ X ∈ candidates l T, (extW f g (T ∪ hole X)).card ≤
      codeBound d k M l * (extW f g T).card := by
  have he (X : Rep n d m k l) :
      extW f g (T ∪ hole X) = (extW f g T).filter (fun e => assigned (hole X) e) := by
    ext e
    rw [mem_filter,in_extW,in_extW]
    simp only [assigned,forall_mem_union,and_assoc]
  simp_rw [he,card_filter]
  rw [sum_comm,Nat.mul_comm,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun e _ => by rw [← card_filter]; exact almost_count e ht

def errorCount (d k M L : ℕ) := ∑ j ∈ range L, 2 * codeBound d k M (j+1)

theorem dirty_count (ht : T.card ≤ M) (hm : 2*(M+2*L) ≤ m)
    (h0 : ∀ c, pop f c = pop g c) (hp : ∀ c, m ≤ pop f c) :
    m * ((extW f g T).filter (fun e => ¬Clean L T e)).card ≤
      errorCount d k M L * (extW f g T).card := by
  let S := fun j : ℕ => (candidates (j+1) T).biUnion (fun X => extW f g (T ∪ X.edges))
  have hs : (extW f g T).filter (fun e => ¬Clean L T e) ⊆ (range L).biUnion S := by
    intro e he
    obtain ⟨he,h⟩ := mem_filter.mp he
    obtain ⟨j,hj,X,hx,hg⟩ := dirty h
    refine mem_biUnion.mpr ⟨j,hj,mem_biUnion.mpr ⟨X,hx,?_⟩⟩
    rw [extW_union]
    exact mem_filter.mpr ⟨he,hg⟩
  refine (Nat.mul_le_mul_left m ((card_le_card hs).trans card_biUnion_le)).trans ?_
  rw [mul_sum,errorCount,sum_mul]
  apply sum_le_sum
  intro j hj
  rw [Nat.mul_assoc]
  refine le_trans ?_ (Nat.mul_le_mul_left _ (missing_sum (l:=j+1) f g ht))
  refine (Nat.mul_le_mul_left m (card_biUnion_le (s:=candidates (j+1) T)
    (t:=fun X => extW f g (T ∪ X.edges)))).trans ?_
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro X hx
  obtain ⟨hx,_,ha⟩ := mem_filter.mp hx
  refine hole_count ha (X.out_mem _) ?_ h0 hp
  rw [(in_reps.mp hx).card]
  rw [mem_range] at hj
  omega
end
end Occupy
