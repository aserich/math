module
public import Sockets.Network

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} {n k m d N j l : ℕ} {a b C c t δ ε : ℝ}
  {tag : Fin k → Y} {i u : Fin k} {r z : Fin n} {D E : Fin k → Rate Q}
variable [Fintype S] {M : Model S Q k} {A A' : Sheet Q k n} {e σ τ : Design n tag}
  {K L : Rate (Config S n)} {p : Dist S} {q : Dist (Config S n)}

def incident (e : Design n tag) (z r : Fin n) (i : Fin k) : ℝ :=
  if (e.val (r,i)).1 = z then 1 else 0

theorem incident_nn (e : Design n tag) (z r : Fin n) (i : Fin k) :
    0 ≤ incident e z r i := by unfold incident;split <;> norm_num

theorem total_incident (e : Design n tag) (z : Fin n) :
    ∑ r, ∑ i, incident e z r i = k := by
  let f (x : Wire n k) : ℝ := if x.1 = z then 1 else 0
  have he := Equiv.sum_comp e.val f
  simp only [Fintype.sum_prod_type] at he
  refine he.trans ?_
  rw [sum_comm]
  simp [f]

theorem wire_diff (e σ : Design n tag) {x y w : Wire n k}
    (h : kind n tag x = kind n tag y)
    (hx : w ≠ σ⁻¹.val x) (hy : w ≠ σ⁻¹.val y) :
    (e * trade h * σ).val w = (e*σ).val w := by
  have h1 : σ.val w ≠ x := fun he => hx ((deck_inv _ _).symm.trans (congrArg σ⁻¹.val he))
  have h2 : σ.val w ≠ y := fun he => hy ((deck_inv _ _).symm.trans (congrArg σ⁻¹.val he))
  simp only [deck_mul,trade_off h h1 h2]

theorem two_hit {I : Type} [Fintype I] [DecidableEq I] {U V : I → Rate S}
    (h : ∀ i, Block (U i) b) (v : ∀ i, Block (V i) b) (x y : I)
    (he : ∀ i, i ≠ x → i ≠ y → U i = V i) (i : I) :
    Change (U i) (V i)
      ((if i = x then 4*b else 0) + (if i = y then 4*b else 0)) := by
  have hb := (h i).nn
  split_ifs with h1 h2 h2
  · exact (change_block (h i) (v i)).raise (le_add_of_nonneg_right (by positivity))
  · rw [add_zero]
    exact change_block (h i) (v i)
  · rw [zero_add]
    exact change_block (h i) (v i)
  rw [zero_add,he i h1 h2]
  exact Change.refl _

variable [DecidableEq Y]

namespace Ready

theorem at_mask (h : Ready M tag b) (l : Legal A b) (e : Design n tag) (z r : Fin n) :
    Mask (outside z) (atRow M A e r)
      ((2*roof k b) * ∑ i, incident e z r i) := by
  by_cases hh : ∃ i, (e.val (r,i)).1 = z
  · obtain ⟨i,hi⟩ := hh
    have hu : 1 ≤ ∑ j, incident e z r j := by
      simpa only [incident,hi,ite_true] using single_le_sum (f := incident e z r)
        (fun j _ => incident_nn _ _ _ j) (mem_univ i)
    exact (Mask.drop (h.row l e r) _).raise (le_mul_of_one_le_right
      (mul_nonneg (by norm_num) (h.row l e r).nn) hu)
  push Not at hh
  have hs : ∑ i, incident e z r i = 0 := sum_eq_zero fun i _ => ite_eq_right (hh i)
  rw [hs,mul_zero]
  exact Mask.pull (row_block (l r) h.fac) (fun _ _ ho => funext fun i =>
    congrArg (M.port _) (ho _ (hh i)))

theorem net_mask (h : Ready M tag b) (l : Legal A b) (e : Design n tag) (z : Fin n) :
    Mask (outside z) (network M A e) (2*roof k b + 2*roof k b*k) := by
  have hs (r) : Mask (outside z) (observed M r) (if r=z then 2*roof k b else 0) := by
    split
    · exact Mask.drop (h.site r) _
    next hn => exact Mask.pull h.loc (fun _ _ ho => ho r hn)
  have hc := mask_stack h.top h.site hs
  rw [sum_ite_eq',ite_eq_left (mem_univ _)] at hc
  have hh := mask_stack h.top (h.row l e) (h.at_mask l e z)
  rw [← mul_sum,total_incident] at hh
  exact hc.times hh (stack_block h.top h.site) (stack_block h.top (h.row l e))

theorem net_swap (h : Ready M tag b) (l : Legal A b) (e σ : Design n tag)
    {x y : Wire n k} (hxy : kind n tag x = kind n tag y) :
    Change (network M A (e*trade hxy*σ)) (network M A (e*σ)) (8*roof k b) := by
  let r := (σ⁻¹.val x).1
  let s := (σ⁻¹.val y).1
  have he (z) (hz : z ≠ r) (hs : z ≠ s) :
      atRow M A (e*trade hxy*σ) z = atRow M A (e*σ) z := by
    unfold atRow
    congr 1
    exact funext fun q => funext fun i => by
      rw [readRow,readRow,wire_diff e σ hxy
        (fun hh => hz (congrArg Prod.fst hh)) (fun hh => hs (congrArg Prod.fst hh))]
  have hc := change_stack h.top (h.row l _) (h.row l _) (two_hit (h.row l _) (h.row l _) r s he)
  rw [sum_add_distrib,sum_ite_eq',sum_ite_eq',ite_eq_left (mem_univ _),
    ite_eq_left (mem_univ _),show 4*roof k b + 4*roof k b = 8*roof k b by ring] at hc
  exact hc.pre (stack_block h.top h.site)

end Ready
end
end Sockets

