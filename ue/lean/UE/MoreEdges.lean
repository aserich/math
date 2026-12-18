module
public import UE.Simple

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section

open scoped Classical
variable {A M V D : Type} [Fintype A] [Fintype M] [Fintype V] [Fintype D]
  {k n m l j q : ℕ} {a b c t r p s ε δ : ℝ} {W : Rules A M k}
variable [DecidableEq A] [DecidableEq V]

variable [NeZero q] (H : Finset (V → Fin q) → Prop)

theorem assess_less (hH : ∀ X Y, X ⊆ Y → H X → H Y) (x : Table V (m+l) k) :
    assess H x ≤ assess H (m:=m) (fun i => x (i.castAdd l)) := by
  let L := uniformLaw (Catalogue q k)
  let f {j : ℕ} (z : Table V j k) (s : Config (Catalogue q k) j) :=
    mask (H (pool (entire q k) (z,s)))
  have he (j) (y : Table V j k) : assess H y = (iid L j).E (f y) := by
    rw [show L = uniformLaw _ from rfl, iid_uniform]
    rfl
  rw [he,he,iid_append]
  apply Dist.mono
  intro u
  refine le_trans (Dist.mono _ ?_) (Dist.const _ _).le
  intro v
  apply mask_mono
  apply hH
  intro z hz
  refine mem_filter.mpr ⟨mem_univ _,fun j => ?_⟩
  have hh : solves (entire q k) (x,Fin.append u v) z := (mem_filter.mp hz).2
  simpa only [Fin.append_left] using hh (j.castAdd l)

theorem simple_anti (hH : ∀ X Y, X ⊆ Y → H X → H Y)
    (hj : j ≤ m) (hm : m ≤ Fintype.card (Slice V k)) :
    simpleMean H m k ≤ simpleMean H j k := by
  have : Nonempty (Graph V m k) := slice_ne hm
  have : Nonempty (Fin m ↪ Slice V k) := inj_ne hm
  have : Nonempty (Graph V j k) := slice_ne (hj.trans hm)
  have : Nonempty (Fin j ↪ Slice V k) := inj_ne (hj.trans hm)
  rw [sample_simple H (arrange V k),sample_simple H (arrange V k),
    ← uniform_prefix (Fin.castLEEmb hj)]
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hj
  exact Dist.mono _ fun _ => assess_less H hH _

end
end UE

