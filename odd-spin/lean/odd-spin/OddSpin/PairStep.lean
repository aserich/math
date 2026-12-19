module
public import OddSpin.SignedInsertion
public import OddSpin.L2Mean

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Pairing a coefficient with an old observable -/

variable {n k : ℕ} {T : Shape} {ms : List ℝ} {F : Observable} {A : Team} {v g : Shape → ℝ}

def pairU (n : ℕ) (v g : Shape → ℝ) := ∫ T, v T * g T ∂law n

lemma initial (hk : k≤n) : MeasurePreserving (pick k id) (law n) (law k) :=
  sample hk (fun _ hi => hi.trans_le hk) (Set.injOn_id _)

lemma prefix_add (h : Valid n T) (i : ℕ) (t : ℝ) :
    pick n id (add T n i t) = T := by
  rw [← h.pick_id] -- truncate the input and compare old entries
  ext j k
  by_cases he : j<n ∧ k<n
  · rw [pick_at he.1 he.2,id_eq,id_eq,add_old he.1.ne he.2.ne]
  simp [pick,he]

lemma pair_fresh (hn : 0<n) (hv : Test v) (hg : Reads (n+1) ms g) :
    pairU n v (fun T => fresh n T g) =
      n * pairU (n+1) (fun U => v (pick n id U)) g := by
  let h := fun U => v (pick n id U) * g U
  have hh : Test h := (hv.comp (pick_meas ..)).mul hg.test
  obtain ⟨_,hb⟩ := hh.bd
  have hl := grow_integral hn hh.meas hb
  have he : pairU n v (fun T => fresh n T g) = ∫ T, fresh n T h ∂law n := by
    refine integral_congr_ae ?_
    filter_upwards [valid_ae n] with T ht
    rw [← fresh_scale]
    apply fresh_congr
    intro i _ t _
    simp only [h,prefix_add ht]
  rw [he]
  change _ = (n:ℝ) * ∫ U, h U ∂law (n+1)
  rw [hl,mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne')]

lemma pair_step (hn : 0<n) (hv : Test v) (hf : Known ms F) (hs : smallSet n A) :
    pairU n v (step F n A) =
      (∑ i ∈ Finset.range n \ A, pairU n v (F n (insert i A))) -
        n * pairU (n+1) (fun U => v (pick n id U)) (F (n+1) (insert n A)) := by
  have ha := hf _ _ (insert_small hs)
  have hh (i : ℕ) (hi : i ∈ Finset.range n \ A) :=
    (hv.mul (hf _ _ (oldSmall hs hi)).test).int (law n)
  rw [← pair_fresh hn hv ha]
  simp only [pairU,step,mul_sub,Finset.mul_sum]
  rw [integral_sub (integrable_finsetSum _ hh) ((hv.mul ha.fresh.test).int _),
    integral_finsetSum _ hh]

lemma pair_coef (F : Observable) (A : Team) (v : Shape → ℝ) (n j : ℕ) :
    pairU n v (coef F (j+1) n A) =
      ((j:ℝ)+1)⁻¹ * pairU n v (step (coef F j) n A) := by
  simp only [pairU,coef,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun T => mul_left_comm ..)


end
end OddSpin.Layer
