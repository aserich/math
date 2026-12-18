module
public import Incidence.PairSampling

@[expose] public section
open Selection Finset Filter Topology Real Sockets
open scoped Classical
noncomputable section
namespace Codes.Simple.ParallelPairs

variable {Y : Type} {n k d m j : ℕ} {tag : Fin k → Y}
  {v : Fin k → Fin d} {w : Fin k → Fin m}


variable [DecidableEq Y]

def targets (tag : Fin k → Y) (v : Fin k → Fin d) (i j : Fin k) :=
  (lane tag i ×ˢ lane tag j).filter fun z => v z.1 = v z.2 ∧ z.1 ≠ z.2
def coincident (e : Design n tag) (v : Fin k → Fin d) (F : Finset (Fin n)) (i j : Fin k) :=
  (candidates tag F i j).filter fun z => owner v (e.val z.1) = owner v (e.val z.2)
def project (e : Design n tag) (p : Wire n k × Wire n k) :=
  ((e.val p.1).1, (e.val p.1).2, (e.val p.2).2)
def expand (e : Design n tag) (t : Fin n × Fin k × Fin k) :=
  (e.val.symm (t.1,t.2.1), e.val.symm (t.1,t.2.2))

theorem project_spec (e : Design n tag) {i j : Fin k} {a : Wire n k × Wire n k}
    {F : Finset (Fin n)} (h : a ∈ coincident e v F i j) :
    project e a ∈ (univ : Finset (Fin n)) ×ˢ targets tag v i j ∧
    expand e (project e a) = a := by
  obtain ⟨ha,hb⟩ := mem_filter.mp h
  obtain ⟨h0,h1⟩ := Prod.mk.inj hb
  obtain ⟨hp,hn⟩ := mem_filter.mp ha
  obtain ⟨hl,hr⟩ := mem_product.mp hp
  have he : (e.val a.1).2 ≠ (e.val a.2).2 := fun hx =>
    hn (e.val.injective (Prod.ext h0 hx))
  refine ⟨mem_product.mpr ⟨mem_univ _,mem_filter.mpr
    ⟨mem_product.mpr ⟨lane_mem.mpr ((wire_tag e _).trans (lane_mem.mp (mem_product.mp hl).2)),
      lane_mem.mpr ((wire_tag e _).trans (lane_mem.mp (mem_product.mp hr).2))⟩,h1,he⟩⟩,?_⟩
  change (e.val a.1).1 = (e.val a.2).1 at h0
  simp only [expand,project,Prod.mk.eta,Equiv.symm_apply_apply]
  rw [h0]
  simp

theorem upper_coincidence (e : Design n tag) (i j : Fin k) (v : Fin k → Fin d)
    (F : Finset (Fin n)) :
    (coincident e v F i j).card ≤ n * (targets tag v i j).card := by
  let T := (univ : Finset (Fin n)) ×ˢ targets tag v i j
  rw [show n * _ = T.card by simp [T]]
  apply card_le_card_of_injOn (project e)
  · exact fun _ ha => (project_spec e ha).1
  intro a ha b hb he
  rw [← (project_spec e ha).2,← (project_spec e hb).2,he]

def fresh (e : Design n tag) (A : Finset (Occ n w)) :=
  univ \ ((seen A ×ˢ (univ : Finset (Fin k))).image fun u => (e.val u).1)
omit [DecidableEq Y] in
theorem many (e : Design n tag) (A : Finset (Occ n w)) :
    n - A.card*k ≤ (fresh e A).card := by
  rw [fresh,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  apply Nat.sub_le_sub_left
  apply card_image_le.trans
  rw [card_product,card_univ,Fintype.card_fin]
  exact Nat.mul_le_mul_right _ card_image_le

theorem recover (e : Design n tag) {A : Finset (Occ n w)} {r : Fin n} (hr : r ∈ fresh e A)
    {i u : Fin k} (hu : u ∈ lane tag i) : e.val.symm (r,u) ∈ unused A ×ˢ lane tag i := by
  have he := wire_tag e (e.val.symm (r,u))
  rw [Equiv.apply_symm_apply] at he
  refine mem_product.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,?_⟩,lane_mem.mpr
    (he.symm.trans (lane_mem.mp hu))⟩
  intro hh
  exact (mem_sdiff.mp hr).2 (mem_image.mpr ⟨_,mem_product.mpr ⟨hh,
    mem_univ (e.val.symm (r,u)).2⟩,by simp⟩)

theorem lower_coincidence (e : Design n tag) (i j : Fin k) (v : Fin k → Fin d)
    (A : Finset (Occ n w)) :
    (n-A.card*k) * (targets tag v i j).card ≤ (coincident e v (unused A) i j).card := by
  have hb := Nat.mul_le_mul_right (targets tag v i j).card (many e A)
  rw [← card_product] at hb
  apply hb.trans
  apply card_le_card_of_injOn (expand e)
  · intro p hp
    obtain ⟨hr,ht⟩ := mem_product.mp hp
    obtain ⟨hu,hv,hn⟩ := mem_filter.mp ht
    obtain ⟨hl,hq⟩ := mem_product.mp hu
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨recover e hr hl,recover e hr hq⟩,?_⟩,?_⟩
    · exact fun h => hn (Prod.mk.inj (e.val.symm.injective h)).2
    · simp [expand,owner,hv]
  intro a _ b _ he
  simpa [expand,project] using congrArg (project e) he
end Codes.Simple.ParallelPairs
