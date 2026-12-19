module

public import Capacity.Simplex
public import Capacity.Region

/-! A common input law for a class of one-sender channels and the
exact Shannon endpoint for any single finite channel. -/
@[expose] public section
namespace Capacity
open Filter Finset MAC
open scoped Topology
noncomputable section

namespace DMC
variable {A : Type} [Fintype A]
abbrev Single (A : Type) := fun _ : Unit ↦ A
def alone (W : Ch A) : Ch (Input (Single A)) := Ch.pull (fun x ↦ x ()) W
def family (F : Ch A → Prop) : Class (Single A) := fun U ↦ ∃ W,F W ∧ U = alone W

theorem single_cut (p : Product (Single A)) (W : Ch A) :
    cut (alone W) p univ = W.info (p ()) := by
  have he (u v : Input (Single A)) : replace univ u v = v := by
    funext j
    simp [replace]
  simp only [cut_formula,he,FD.const]
  refine Eq.trans (FD.pay_map (FD.pi p) (fun u ↦ u ()) W.law) ?_
  rw [FD.pi_marginal]
  rfl

theorem average (D : Design (Single A)) (W : Ch A) :
    D.rate (alone W) univ ≤ W.info (D.law.bind (fun j ↦ D.use j ())) := by
  simp only [Design.rate,single_cut,Ch.info]
  rw [FD.pay_mix]
  exact le_add_of_nonneg_left (FD.pay_nonneg _ _)

theorem common (F : Ch A → Prop) (r : ℝ) :
    Shannon (family F) (fun _ ↦ r) ↔
      0 ≤ r ∧ ∃ p : FD A,∀ W,F W → r ≤ W.info p := by
  constructor
  · intro h
    choose D hd using fun n : ℕ ↦ h.2 (1/((n:ℝ)+1)) (by positivity)
    let p : ℕ → FD A := fun n ↦ (D n).law.bind (fun j ↦ (D n).use j ())
    obtain ⟨q,f,hf,hh⟩ := FD.subseq p
    refine ⟨h.1 (),q,fun W hW ↦ ?_⟩
    have hu := (FD.tendsto_pay W.law (p:=fun n ↦ p (f n)) hh).add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp hf.tendsto_atTop)
    rw [add_zero] at hu
    apply ge_of_tendsto hu
    refine Eventually.of_forall fun n ↦ ?_
    have ht := hd (f n) (alone W) ⟨W,hW,rfl⟩ univ
    simp only [total,sum_const,card_univ,Fintype.card_unit,one_smul] at ht
    exact ht.trans (add_le_add_left (average _ W) _)
  rintro ⟨hr,p,hp⟩
  let D : Design (Single A) := ⟨Unit,FD.pure (),fun _ _ ↦ p⟩
  refine ⟨fun _ ↦ hr,fun ε he ↦ ⟨D,?_⟩⟩
  rintro _ ⟨W,hW,rfl⟩ S
  by_cases hs : S = ∅
  · rw [hs,total,sum_empty]
    exact add_nonneg (D.law.nonneg fun _ ↦ cut_nn _ _ _) he.le
  have su : S = univ := by
    obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr hs
    exact eq_univ_of_forall (fun i ↦ Subsingleton.elim j i ▸ hj)
  rw [su]
  simp only [Design.rate,FD.pure_E,D,single_cut,total,sum_const,card_univ,
    Fintype.card_unit,one_smul]
  exact (hp W hW).trans (le_add_of_nonneg_right he.le)

theorem compound (F : Ch A → Prop) (r : ℝ) :
    Universal (family F) (fun _ ↦ r) ↔
      0 ≤ r ∧ ∃ p : FD A,∀ W,F W → r ≤ W.info p :=
  (full_region _ _).trans (common F r)

theorem capacity [Nonempty A] (W : Ch A) (r : ℝ) :
    Universal (family (· = W)) (fun _ ↦ r) ↔ 0 ≤ r ∧ r ≤ W.capacity := by
  obtain ⟨p,hp,hm⟩ := W.has_max
  rw [compound,hp]
  exact and_congr_right (fun _ ↦
    ⟨by rintro ⟨q,hq⟩;exact (hq W rfl).trans (hm q),
      fun h ↦ ⟨p,fun V hv ↦ hv.symm ▸ h⟩⟩)

theorem endpoint [Nonempty A] (W : Ch A) :
    Universal (family (· = W)) (fun _ ↦ W.capacity) := by
  obtain ⟨p,hp,_⟩ := W.has_max
  exact (capacity _ _).mpr ⟨hp.symm ▸ W.info_nonneg p,le_rfl⟩

end DMC
end
end Capacity

