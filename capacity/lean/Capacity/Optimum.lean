module

public import Capacity.SubsetWitness

/-! Exact value and all minimizers, at arbitrary rates, including ties. -/
@[expose] public section
namespace Capacity
open Real Finset
noncomputable section

namespace Layout
variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Layout ι)
  (Q : Ch P.Visible)

theorem R_mono : Monotone (P.R Q) := by
  intro x y h
  have hv : P.seen Q x ≤ P.seen Q y :=
    Ch.held_mono Q P.read (fun a ↦ h a.1.1 true)
  have hp (i : ι) : P.punct (x i false) ≤ P.punct (y i false) :=
    Ch.held_mono (Ch.null B₂) (fun _ : P.Inner ↦ id)
      (x:=fun _ ↦ x i false) (x':=fun _ ↦ y i false) (fun _ ↦ h i false)
  exact add_le_add (Ch.info_mono _ hv) (sum_le_sum
    fun i _ ↦ mul_le_mul_of_nonneg_left (Ch.info_mono _ (hp i)) (by positivity))

omit [DecidableEq ι] in
theorem V_anti : Antitone P.V := by
  intro x y h
  exact sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left
    (Ch.residual_anti _ (Ch.check_mono (x:=Row.incoming (x i)) (x':=Row.incoming (y i))
       (fun j ↦ h i j.1))) (by positivity))

theorem same_cost {t t' : P.Fixed Q} (h : similar t.y t'.y) :
    P.Ψ Q t = P.Ψ Q t' ∧ similar t.x t'.x := by
  have e : similar t.x t'.x := ⟨t.B.1.trans ((P.send_mono Q h.1).trans t'.B.2),
    t'.B.1.trans ((P.send_mono Q h.2).trans t.B.2)⟩
  have hR := le_antisymm (P.R_mono Q h.1) (P.R_mono Q h.2)
  have hV := le_antisymm (P.V_anti e.2) (P.V_anti e.1)
  have hU : P.U t.y t.x = P.U t'.y t'.x := by
    refine le_antisymm (P.weigh_le ?_) (P.weigh_le ?_)
    · exact fun i b ↦ (Ch.gain_mono _ (h.1 i b) _).trans (Ch.gain_anti _ (e.2 i b) _)
    · exact fun i b ↦ (Ch.gain_mono _ (h.2 i b) _).trans (Ch.gain_anti _ (e.1 i b) _)
  exact ⟨by rw [Ψ,Ψ,hR,hV,hU],e⟩

private theorem top_pair (x : PairList)
    (h : moment (x false).spectrum 0 * moment (x true).spectrum 0 = 1) (b : Bool) :
    Ch.full B₂ ≤ Row.out x b := by
  have hf := moment_range (x false).spectrum 0
  have ht := moment_range (x true).spectrum 0
  apply Row.perfect
  intro q
  apply Ch.perfect_of_m
  cases q
  · exact le_antisymm hf.2 (h.symm.trans_le (mul_le_of_le_one_right hf.1 ht.2))
  · exact le_antisymm ht.2 (h.symm.trans_le (mul_le_of_le_one_left ht.1 hf.2))

private theorem bot_pair (x : PairList)
    (h : moment (x false).spectrum 0 * moment (x true).spectrum 0 = 0) (b : Bool) :
    Row.out x b ≤ Ch.null B₂ := by
  apply Ch.blind
  rcases mul_eq_zero.mp h with h|h
  · exact Ch.Z_null.symm.trans_le ((Ch.Z_anti ((x false).null_of_m h)).trans
      (Row.lower x false b))
  exact Ch.Z_null.symm.trans_le ((Ch.Z_anti ((x true).null_of_m h)).trans
      (Row.lower x true b))

theorem endpoint_mask (t : P.Fixed Q)
    (ht : ∀ i, moment (t.x i false).spectrum 0 * moment (t.x i true).spectrum 0 = 0 ∨
      moment (t.x i false).spectrum 0 * moment (t.x i true).spectrum 0 = 1) :
    ∃ S, similar t.y (mask S) := by
  classical
  let S := univ.filter (fun i ↦
    moment (t.x i false).spectrum 0 * moment (t.x i true).spectrum 0 = 0)
  have hm (i) : i ∈ S ↔
      moment (t.x i false).spectrum 0 * moment (t.x i true).spectrum 0 = 0 := by simp [S]
  refine ⟨S,?_,?_⟩
  · intro i b
    by_cases h : i ∈ S
    · exact (t.D.1 i b).trans ((bot_pair _ ((hm i).mp h) b).trans (Ch.null_le _))
    rw [mask_full S h];exact Ch.le_full _
  intro i b
  by_cases h : i ∈ S
  · exact (mask_blind S h _).trans (Ch.null_le _)
  rw [mask_full S h]
  exact (top_pair _ ((ht i).resolve_left (mt (hm i).mpr h)) b).trans (t.D.2 i b)

/-- A finite input MAC and the integer batch sizes are the only data.
All costs are those of the actual channel experiments. -/
theorem optimum :
    ∃ S₀ : Finset ι, (∀ S, P.slack Q S₀ ≤ P.slack Q S) ∧
      IsLeast (Set.range (P.Ψ Q)) (P.H₀ + P.slack Q S₀) ∧
      ∀ t : P.Fixed Q, P.Ψ Q t = P.H₀ + P.slack Q S₀ ↔
        ∃ S : Finset ι, P.slack Q S = P.slack Q S₀ ∧ similar t.y (mask S) ∧
          similar t.x (P.send Q (mask S)) := by
  have hh := exact_bethe (P:=P.Fixed Q) univ
    (fun i ↦ (P.n i:ℝ)) (fun i ↦ (P.k i:ℝ)) (P.slack Q)
    (fun S ↦ (∑ i ∈ S,(P.n i:ℝ)) - P.I Q S) P.H₀
    (fun t ↦ P.R Q t.y) (fun t ↦ P.V t.x) (fun t ↦ P.U t.y t.x) Fixed.cert
    (fun S _ ↦ by rw [slack];ring)
    (fun S _ ↦ ⟨P.point Q S,P.mask_R Q S,P.mask_V Q S,P.mask_U Q S⟩)
  obtain ⟨S₀,_,hmin,hopt,ht⟩ := hh
  refine ⟨S₀,fun S ↦ hmin S (subset_univ _),hopt,fun t ↦ ?_⟩
  constructor
  · intro hc
    obtain ⟨S,hy⟩ := P.endpoint_mask Q t (fun i ↦ ht t hc i (mem_univ i))
    have ha := P.same_cost Q (t:=t) (t':=P.point Q S) hy
    refine ⟨S,?_,hy,ha.2⟩
    exact add_left_cancel ((P.point_cost Q S).symm.trans (ha.1.symm.trans hc))
  rintro ⟨S,hS,hy,_⟩
  rw [(P.same_cost Q (t:=t) (t':=P.point Q S) hy).1, P.point_cost,hS]

end Layout
end
end Capacity

