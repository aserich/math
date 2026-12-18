module
public import Erasure.UniformImage

@[expose] public section
namespace OnePool.Erasure
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section
variable {n u : ℕ} {σ : Matching n 6} {x : Words n 2} {s : Mask n 2}
    {V : Finset (Fin n × Fin 2)} {T : Finset (Fin n)}
open scoped Classical

def support (x : Words n 2) :=
  univ.filter fun i : Fin n × Fin 2 => x i.1 i.2 = true

def touches (V : Finset (Fin n × Fin 2)) :=
  univ.filter fun z : Fin n × Fin 6 => bitOf bits36 z ∈ V

def target (σ : Matching n 6) (V : Finset (Fin n × Fin 2)) :=
  (touches V).image fun i => (σ.symm i).1

theorem touches_card (V : Finset (Fin n × Fin 2)) : (touches V).card = 3*V.card := by
  let f := fun z : Fin n × Fin 6 => bitOf bits36 z
  have he (i : Fin n × Fin 2) (hi : i ∈ V) :
      ((touches V).filter fun z => f z = i).card = 3 := by
    have hu : (touches V).filter (fun z => f z = i) =
        ({i.1} : Finset (Fin n)) ×ˢ atCheck bits36 i.2 := by
      ext z
      rw [mem_filter,touches,mem_filter,mem_product,mem_singleton,check_mem]
      change (z ∈ univ ∧ f z ∈ V) ∧ f z = i ↔ _
      constructor
      · exact fun h => Prod.mk.inj (show (z.1,bits36 z.2) = (i.1,i.2) from h.2)
      intro h
      have hh : f z = i := Prod.ext h.1 h.2
      exact ⟨⟨mem_univ _,hh.symm ▸ hi⟩,hh⟩
    rw [hu,card_product,card_singleton,one_mul]
    exact three _
  have ht := sum_fiberwise_of_maps_to (s := touches V) (t := V) (g := f)
    (fun _ hz => (mem_filter.mp hz).2) (fun _ => (1:ℕ))
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] at ht
  rw [← ht,sum_congr rfl he,sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]

theorem another (hx : x ∈ solutions bits36 checks σ) (i : Fin n × Fin 6)
    (hi : i ∈ touches (support x)) :
    ∃ j ∈ touches (support x), j ≠ i ∧ (σ.symm j).1 = (σ.symm i).1 := by
  let z := σ.symm i
  have he (j : Fin n × Fin 6) :
      j ∈ touches (support x) ↔ x j.1 (bits36 j.2) = true := by
    rw [touches,mem_filter,support,mem_filter]
    simp [bitOf]
  by_contra! h
  have ht := (mem_filter.mp hx).2 z.1 0
  have ha : atCheck checks 0 = univ := by ext;simp [checks]
  rw [ha,prod_eq_single z.2] at ht
  · have hh : σ (z.1,z.2) = i := σ.apply_symm_apply _
    rw [hh,(he i).mp hi] at ht
    norm_num [bit] at ht
  · intro j _ hj
    have hm : x (σ (z.1,j)).1 (bits36 (σ (z.1,j)).2) = false := by
      apply Bool.eq_false_iff.mpr
      intro hu
      have hd : σ (z.1,j) ≠ i := fun hv => hj (congrArg Prod.snd
        ((σ.symm_apply_eq).mpr hv.symm).symm)
      exact h (σ (z.1,j)) ((he _).mpr hu) hd (by rw [σ.symm_apply_apply])
    simp [hm,bit]
  simp


end
end OnePool.Erasure
