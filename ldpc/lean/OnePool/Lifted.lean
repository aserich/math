module
public import OnePool.VariancePlans

@[expose] public section
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
noncomputable section
namespace Codes.Density

namespace Wiring
open scoped Classical
variable {n d k m b : ℕ}

def extend (n : ℕ) (v : Fin k → Fin d) : Wire n k → Wire n d :=
  fun i => (i.1,v i.2)

theorem mem_pairs {X Z : Type} [Fintype X] [DecidableEq X] (g : X → Z) (p : X × X) :
    p ∈ pairs g ↔ g p.1 = g p.2 ∧ p.1 ≠ p.2 := by simp [pairs]
theorem mem_avoid {X Y : Type} [Fintype X] [DecidableEq X] (v : X → Y) (A : Finset (X × X)) (e : Match X) :
    e ∈ avoid v A ↔ ∀ p ∈ A, v (e.val p.1) ≠ v (e.val p.2) := by simp [avoid]

theorem sizes {v : Fin k → Fin d} (h : ∀ i, (atCheck v i).card ≤ b) (n : ℕ) :
    Bounded (extend n v) b := by
  intro i
  apply le_trans _ (h (v i.2))
  refine card_le_card_of_injOn Prod.snd ?_ ?_
  · intro j hj
    exact check_mem.mpr (Prod.mk.inj ((fibre_iff (extend n v) (x:=i) (y:=j)).mp hj)).2
  · intro j hj r hr h'
    exact Prod.ext ((Prod.mk.inj ((fibre_iff (extend n v) (x:=i) (y:=j)).mp hj)).1.trans
      (Prod.mk.inj ((fibre_iff (extend n v) (x:=i) (y:=r)).mp hr)).1.symm) h'

theorem simple_iff (v : Fin k → Fin d) (w : Fin k → Fin m) (e : Match (Wire n k)) :
    e ∈ avoid (extend n v) (pairs (extend n w)) ↔
      ∀ r : Fin n, ∀ i j : Fin k, w i = w j → i ≠ j →
        ((e.val (r,i)).1,v (e.val (r,i)).2) ≠ ((e.val (r,j)).1,v (e.val (r,j)).2) := by
  refine (mem_avoid _ _ e).trans ?_
  constructor
  · intro he r i j h hne
    exact he ((r,i),(r,j))
      ((mem_pairs _ _).mpr ⟨Prod.ext rfl h,fun hh => hne (Prod.mk.inj hh).2⟩)
  · intro h
    rintro ⟨⟨r,i⟩,s,j⟩ hp
    obtain ⟨hx,hne⟩ := (mem_pairs _ _).mp hp
    have hrs : r=s := (Prod.mk.inj hx).1
    subst s
    exact h r i j (Prod.mk.inj hx).2 (fun ht => hne (Prod.ext rfl ht))

end Wiring

variable {A R : Type} [Fintype A] [Fintype R] {V : A → ℕ} {K : R → ℕ}

def maxArity (V : A → ℕ) (K : R → ℕ) := univ.sup V + univ.sup K

theorem kLimit {D : ℕ → Lists V K} {C : Counts V K} (g : Growth D C) :
    Tendsto (fun n => ((D n).k:ℝ)) atTop atTop := by
  have hh : Tendsto (fun n => ((D n).k:ℝ)/(D n).d) atTop (𝓝 C.mean) :=
    g.2.mean.congr (fun n => (D n).bits_sum)
  apply (hh.pos_mul_atTop C.pos g.1).congr
  intro n
  exact div_mul_cancel₀ _ (by exact_mod_cast NeZero.ne _)

theorem k_bound (D : Lists V K) : (D.k:ℝ) ≤ maxArity V K * (D.d:ℝ) := by
  let b := maxArity V K
  have he : (D.k:ℝ)/D.d ≤ b := by
    rw [← D.bits_sum]
    exact (D.bits.mono (g:=fun _ => (b:ℝ)) (fun a =>
      Nat.cast_le.mpr ((le_sup (mem_univ a)).trans (Nat.le_add_right _ _)))).trans_eq (D.bits.const _)
  exact (div_le_iff₀ (by exact_mod_cast NeZero.pos D.d : 0 < (D.d:ℝ))).mp he

end Codes.Density
