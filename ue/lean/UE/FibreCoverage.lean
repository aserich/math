module
public import UE.Repair
public import UE.FibreAgreement

@[expose] public section
namespace UE.Fibre
open Real Finset Filter Topology
open scoped Classical
noncomputable section
variable {k m K n : ℕ} {p t ε δ z y : ℝ} {L : ℕ → ℕ}
  {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]

/-- A first-moment bound for the vertices lacking a bounded repair. -/
def Coverage (k : ℕ) (L : ℕ → ℕ) (p : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V], Fintype.card V = n →
    (draw V k (L n)).E (fun x =>
      1 - ((Finset.univ.filter (Repair.Free x K)).card:ℝ) / n) ≤ p + δ

def roots (x : Table V m k) (K : ℕ) := univ.filter (Repair.Free x K)

def remainder (x : Table V m k) (K : ℕ) :=
  (1-((roots x K).card:ℝ)/Fintype.card V) - fraction x

omit [Nonempty V] in
theorem disjoint (x : Table V m k) (K : ℕ) : Disjoint (roots x K) (backbone x) :=
  disjoint_left.mpr fun _ hi => Repair.outside (mem_filter.mp hi).2

theorem remainder_nn (x : Table V m k) (K : ℕ) : 0 ≤ remainder x K := by
  have hn : (0:ℝ) < Fintype.card V := by positivity
  have hh := card_le_univ (roots x K ∪ backbone x)
  rw [card_union_of_disjoint (disjoint x K)] at hh
  have he : ((roots x K).card:ℝ) + (backbone x).card ≤ Fintype.card V := by exact_mod_cast hh
  rw [remainder,fraction_def,sub_sub,← add_div,sub_nonneg,div_le_iff₀ hn,one_mul]
  exact he

theorem remainder_small {x : Table V m k} (h : remainder x K ≤ t) :
    (Fintype.card V:ℝ) ≤ (roots x K).card + ((backbone x).card:ℝ) + t * Fintype.card V := by
  have hn : (0:ℝ) < Fintype.card V := by positivity
  rw [remainder,fraction_def,sub_sub,← add_div,sub_le_comm,le_div_iff₀ hn] at h
  linarith

theorem mean_fraction (P : Dist (Table V m k)) (hp : p ≤ 1)
    (ht : 0 < t) (h : chance P (fun x => t ≤ |fraction x-p|) ≤ t) :
    p-2*t ≤ P.E fraction := by
  have h1 (x : Table V m k) :
      p-t ≤ fraction x + mask (t ≤ |fraction x-p|) := by
    by_cases h2 : t ≤ |fraction x-p|
    · rw [keep h2]
      linarith only [ht,hp,(fraction_mem x).1]
    rw [drop h2]
    linarith only [not_le.mp h2,neg_le_abs (fraction x-p)]
  have he := P.mono h1
  rw [P.const,P.add] at he
  unfold chance at h
  linarith only [h,he]

/-- Simultaneous control of the largest optimizer and the fraction left over.
    No concentration theorem for the number of free vertices is required. -/
theorem covered (hk : 3 ≤ k) (hz : 0 < z) (he : truncMean z = k) (hy : z < y)
    (hm : HasRate L (density k y)) (hf : Coverage k L (survival y))
    (ht : 0 < t) (hd : 0 < δ) :
    ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      Fintype.card V = n → chance (draw V k (L n))
        (fun x => ¬(|fraction x-survival y| ≤ t ∧ remainder x K ≤ t)) ≤ δ := by
  let e := t*δ/6
  have he' : 0 < e := by unfold e; positivity
  obtain ⟨K,hK⟩ := hf e he'
  refine ⟨K,?_⟩
  filter_upwards [hK,backbone_limit hk hz he hy hm he' he',
    backbone_limit hk hz he hy hm ht (half_pos hd)] with n h1 h2 h3
  intro V _ _ _ hv
  subst n
  let P := draw V k (L (Fintype.card V))
  have hb : ∀ a d : ℝ, chance P (fun x => a ≤ |(backbone x).card/(Fintype.card V:ℝ) - survival y|) ≤ d →
      chance P (fun x => a ≤ |fraction x-survival y|) ≤ d := by
    intro a d
    simp only [fraction_def]
    exact id
  have hmean := mean_fraction P (surv (hz.trans hy)).2.le he' (hb e e (h2 rfl))
  have hr : P.E (fun x => remainder x K) ≤ 3*e := by
    unfold remainder
    rw [P.sub]
    have hu := h1 (V:=V) rfl
    unfold roots P at *
    linarith only [hu,hmean]
  have ht' : chance P (fun x => t < remainder x K) ≤ δ/2 := by
    refine (markov P (f:=fun x => remainder x K) (fun x => remainder_nn x K)
      ht (fun x hx => hx.le)).trans ?_
    rw [div_le_iff₀ ht]
    unfold e at hr
    linarith only [hr]
  refine (chance_mono P ?_).trans ((chance_pair P _ _).trans
    ((add_le_add (hb t (δ/2) (h3 rfl)) ht').trans_eq (add_halves δ)))
  intro x hx
  exact or_iff_not_imp_left.mpr fun h => lt_of_not_ge fun hl => hx ⟨(not_le.mp h).le,hl⟩

end
end UE.Fibre
