import OnePool.Statement
open Real Finset
noncomputable section
namespace Codes.Pools
variable {n : ℕ}
abbrev Sockets (n : ℕ) := Fin n × Fin 3
abbrev Wiring (n : ℕ) := Equiv.Perm (Sockets n)
abbrev Labels (n : ℕ) := Finset (Fin n) × Finset (Fin n)
def ports (s : Finset (Fin n)) := s ×ˢ (univ : Finset (Fin 3))
def combined (z : Labels n) := (z.1 ×ˢ ({0} : Finset (Fin 3))) ∪
  (z.2 ×ˢ ({1,2} : Finset (Fin 3)))

theorem combined_inj : Function.Injective (combined (n:=n)) := by
  intro z w h
  apply Prod.ext
  · ext i
    simpa [combined] using (show (i,0) ∈ combined z ↔ (i,0) ∈ combined w by rw [h])
  · ext i
    simpa [combined] using (show (i,1) ∈ combined z ↔ (i,1) ∈ combined w by rw [h])

theorem combined_size (z : Labels n) : (combined z).card = z.1.card + 2*z.2.card := by
  have hd : Disjoint (z.1 ×ˢ ({0} : Finset (Fin 3))) (z.2 ×ˢ ({1,2} : Finset (Fin 3))) := by
    rw [disjoint_left]
    rintro ⟨i,j⟩ h1 h2
    have h0 := (mem_product.mp h1).2
    have h3 := (mem_product.mp h2).2
    simp at h0
    subst j
    simp at h3
  rw [combined,card_union_of_disjoint hd]
  simp [mul_comm]

def hit (s t : Finset (Sockets n)) (e : Wiring n) : ℝ :=
  if s.map e.toEmbedding = t then 1 else 0

theorem transport {s t a b : Finset (Sockets n)} (hs : s.card = a.card) (ht : t.card = b.card) :
    ∑ e, hit s t e = ∑ e, hit a b e := by
  obtain ⟨l,hl⟩ := Equiv.Perm.exists_map_finset_eq a s hs.symm
  obtain ⟨r,hr⟩ := Equiv.Perm.exists_map_finset_eq t b ht
  apply Fintype.sum_equiv ((Equiv.mulRight l).trans (Equiv.mulLeft r))
  intro e
  have he : a.map (r * (e * l)).toEmbedding = (s.map e.toEmbedding).map r.toEmbedding := by
    rw [← hl,map_map,map_map]
    rfl
  change hit s t e = hit a b (r * (e * l))
  simp only [hit,he,← hr,map_inj]

def count (e : Wiring n) := ∑ z : Labels n, hit (ports z.1) (ports z.2) e

theorem expected_bound (n : ℕ) : ∑ e : Wiring n, count e ≤ (n+1 : ℝ) * Fintype.card (Wiring n) := by
  let base (j : ℕ) := ports (univ.filter fun i : Fin n => i.val < j)
  have size (z : Labels n) : (ports z.1).card = (base z.1.card).card := by
    have hc : z.1.card ≤ n := by simpa using z.1.card_le_univ
    have hset : (univ.filter fun i : Fin n => i.val < z.1.card) =
        (univ : Finset (Fin z.1.card)).map (Fin.castLEEmb hc) := by
      ext i
      simp only [mem_filter,mem_univ,true_and,mem_map]
      exact ⟨fun h => ⟨⟨_,h⟩,rfl⟩,by rintro ⟨j,rfl⟩;exact j.isLt⟩
    simp [base,ports,hset]
  have hb (z : Labels n) :
      ∑ e, hit (ports z.1) (ports z.2) e ≤ ∑ e, hit (base z.1.card) (combined z) e := by
    by_cases h : z.1.card = z.2.card
    · exact (transport (size z) (by simp [ports,combined_size,h];ring)).le
    apply sum_le_sum
    intro e _
    have hn : (ports z.1).map e.toEmbedding ≠ ports z.2 := by
      intro he
      apply h
      simpa [ports] using congrArg Finset.card he
    simp [hit,hn]
    split <;> norm_num
  unfold count
  rw [sum_comm]
  refine (sum_le_sum (fun z _ => hb z)).trans ?_
  rw [sum_comm,mul_comm,← nsmul_eq_mul,← card_univ (α:=Wiring n),← sum_const]
  apply sum_le_sum
  intro e _
  let f (z : Labels n) := hit (base z.1.card) (combined z) e
  have hs : ∀ z ∈ (univ : Finset (Labels n)), z.1.card ∈ range (n+1) :=
    fun z _ => mem_range.mpr (Nat.lt_succ_of_le (by simpa using z.1.card_le_univ))
  rw [← sum_fiberwise_of_maps_to (g:=fun z : Labels n => z.1.card) hs f]
  have eq : (n:ℝ)+1 = ∑ _j ∈ range (n+1), (1:ℝ) := by simp
  rw [eq]
  apply sum_le_sum
  intro j _
  let good := univ.filter fun z : Labels n => z.1.card = j
  have he : ∑ z ∈ good, f z = ∑ z ∈ good, if (base j).map e.toEmbedding = combined z then (1:ℝ) else 0 :=
    sum_congr rfl fun z hz => by simp only [f,hit,(mem_filter.mp hz).2]
  rw [he,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  norm_cast
  apply card_le_one.mpr
  intro z hz w hw
  apply combined_inj
  exact Eq.trans (Eq.symm (mem_filter.mp hz).2) (mem_filter.mp hw).2
end Codes.Pools
