module
public import Occupy.Follow

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {n d m k l h L M j : ℕ}
variable {T U V : Pattern n d m k} {a b : Edge n d m k}
variable {X : Rep n d m k l} {D : Rep n d m k h}

open scoped Classical

def Circuit (T : Pattern n d m k) (l : ℕ) : Prop :=
  ∃ _ : NeZero l, ∃ X : Rep n d m k l, X.Sane ∧ X.edges = T

def reps (n d m k l : ℕ) [NeZero l] := univ.filter (fun X : Rep n d m k l => X.Sane)
def spanLen (T : Pattern n d m k) := T.card/2
def Short (L : ℕ) (T : Pattern n d m k) := Circuit T (spanLen T) ∧ spanLen T ≤ L
def short (n d m k L : ℕ) := univ.filter (Short L : Pattern n d m k → Prop)

@[simp] theorem in_reps [NeZero l] : X ∈ reps n d m k l ↔ X.Sane := by simp [reps]
@[simp] theorem in_short : T ∈ short n d m k L ↔ Short L T := by simp [short]

theorem Circuit.rep [NeZero l] (hT : Circuit T l) :
    ∃ X : Rep n d m k l, X.Sane ∧ X.edges = T := by obtain ⟨_,h⟩ := hT; exact h

theorem Rep.Sane.circuit [NeZero l] (H : X.Sane) :
    Circuit X.edges l := ⟨inferInstance,X,H,rfl⟩

theorem Circuit.pos (hT : Circuit T l) : 0 < l := by
  obtain ⟨i,_⟩ := hT
  exact NeZero.pos _

theorem Circuit.card (hT : Circuit T l) : T.card = 2*l := by
  obtain ⟨_,X,H,rfl⟩ := hT
  exact H.card

theorem Circuit.len (hT : Circuit T l) : spanLen T = l := by
  rw [spanLen,hT.card]
  omega

theorem Circuit.short_iff (hT : Circuit T l) : Short L T ↔ l ≤ L := by
  rw [Short,hT.len,and_iff_right hT]

theorem Circuit.thin (hT : Circuit T l) : Thin T := by
  obtain ⟨_,X,H,rfl⟩ := hT
  exact H.thin

theorem Circuit.nonempty (hT : Circuit T l) : T.Nonempty := by
  apply card_pos.mp
  rw [hT.card]
  exact Nat.mul_pos (by decide) hT.pos

theorem Circuit.shared (ht : Circuit T l) (hu : Circuit U h)
    (hv : Thin V) (hs : T ⊆ V) (hg : U ⊆ V) (ha : ¬apart T U) : T = U := by
  obtain ⟨_,X,H,rfl⟩ := ht
  obtain ⟨_,D,G,rfl⟩ := hu
  exact H.shared G hv hs hg ha

theorem Circuit.valid {C : Type} {f : Ports n d → C} {g : Ports m k → C}
    (ht : Circuit T l) (hc : agrees T f g) : Valid T f g := by
  obtain ⟨_,X,H,rfl⟩ := ht
  exact H.valid hc

theorem Short.card (ht : Short L T) : T.card ≤ 2*L :=
  ht.1.card.trans_le (Nat.mul_le_mul_left _ ht.2)

theorem Circuit.orient_count [NeZero l] (ht : Circuit T l) :
    ((reps n d m k l).filter (fun X => X.edges = T)).card = 2*l := by
  rw [← ht.card]
  refine card_bij (fun X _ => X.out 0) ?_ ?_ ?_
  · intro X hX
    rw [← (mem_filter.mp hX).2]
    exact X.out_mem _
  · intro X hX Y hY h
    obtain ⟨hx,ex⟩ := mem_filter.mp hX
    obtain ⟨hy,ey⟩ := mem_filter.mp hY
    exact (in_reps.mp hx).unique (in_reps.mp hy) (ex.trans ey.symm) h
  · intro p hp
    obtain ⟨X,H,rfl⟩ := ht.rep
    obtain ⟨Y,G,he,h⟩ := H.orient hp
    exact ⟨Y,mem_filter.mpr ⟨in_reps.mpr G,he⟩,h⟩

theorem orient_sum [NeZero l] (F : Pattern n d m k → ℝ) :
    ∑ X ∈ reps n d m k l, F X.edges =
      (2*l:ℝ) * ∑ T : Pattern n d m k with Circuit T l, F T := by
  have he (X) (hX : X ∈ reps n d m k l) :
      X.edges ∈ univ.filter (fun T => Circuit T l) :=
    mem_filter.mpr ⟨mem_univ _,(in_reps.mp hX).circuit⟩
  rw [← sum_fiberwise_of_maps_to he (fun X => F X.edges),mul_sum]
  apply sum_congr rfl
  intro T ht
  have hh := (mem_filter.mp ht).2
  rw [show (2*l:ℝ) = ((2*l:ℕ):ℝ) by push_cast; rfl,← hh.orient_count,
    ← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun X hX => congrArg _ (mem_filter.mp hX).2

theorem short_sum (F : Pattern n d m k → ℝ) (L : ℕ) :
    ∑ T ∈ short n d m k L, F T =
      ∑ j ∈ range L, ∑ T : Pattern n d m k with Circuit T (j+1), F T := by
  have h (T) (ht : T ∈ short n d m k L) : spanLen T - 1 ∈ range L := by
    have := (in_short.mp ht).2
    have := (in_short.mp ht).1.pos
    rw [mem_range]
    omega
  rw [← sum_fiberwise_of_maps_to h]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  refine sum_congr ?_ fun _ _ => rfl
  ext T
  simp only [mem_filter,in_short,mem_univ,true_and]
  constructor
  · rintro ⟨ht,he⟩
    have := ht.1.pos
    rw [show j+1=spanLen T by omega]
    exact ht.1
  · intro ht
    exact ⟨ht.short_iff.mpr hj,by rw [ht.len]; omega⟩
end
end Occupy
