import MeasurableOutputs
open Selection Sockets Finset Filter Topology
noncomputable section
namespace Codes.Compare
variable {S Q : Type} [Fintype S] [Fintype Q] {k : ℕ} {a b ε : ℝ}
    {M : Model S Q k} {U : Rate S} {W : Rate (Config Q k)}
    {K : Rate (Config Q k)} 

variable {Y : Type} [DecidableEq Y] {tag : Fin k → Y}


theorem stacked {d : ℕ} (h : 1 ≤ b) {L : Fin d → Rate S}
    (l : ∀ i, Approximable (L i) b) : Approximable (stack L) (b^d) := by
  refine ⟨stack_chan h (fun i => (l i).1),fun δ hδ => ?_⟩
  let e := δ/((d:ℝ)+1)
  have he : 0 < e := by unfold e;positivity
  choose D r s t using fun i => (l i).2 e he
  refine ⟨stack D,stack_block h r,stack_order h h (fun i => (r i).toChan) (fun i => (l i).1) s,?_⟩
  intro p
  refine (GainClose.many (u:=fun _ => e) t h h (fun i => (r i).toChan) (fun i => (l i).1) p).trans ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hh : ((d:ℝ)+1)*e = δ := mul_div_cancel₀ _ (by positivity)
  linarith

theorem row {d : ℕ} (h : 1 ≤ b) {L : Fin d → Rate S}
    (l : ∀ i, Approximable (L i) b) : Approximable (testRow L) (b^d) := by
  apply stacked h
  intro j
  let f : Config S d → S := fun z => z j
  refine ⟨(l j).1.lift_map f,fun δ hδ => ?_⟩
  obtain ⟨U,hu,ho,hg⟩ := (l j).2 _ hδ
  exact ⟨pull U f,hu.map f,pull_order f ho,hg.pullback f⟩

theorem profiles [Nonempty Q] {d m : ℕ} (P : Profile Q Y d m k)
    (h : 1 ≤ b) (l : ∀ i, Approximable (P.obs i) b)
    (r : ∀ j, Approximable (P.fac j) b) :
    ∃ c, Maximum P.model (stage Q k 1) c ∧
      Tendsto P.perVariable atTop (𝓝 (c/d)) ∧
      Tendsto P.posteriorEntropy atTop
        (𝓝 ((entropy P.model.prior - expense P.model + c)/d)) := by
  have ha := row h l
  have hb := stacked h r
  obtain ⟨c,hc,hd,he⟩ := measurable_limit (M:=P.model) (tag:=P.tag)
    (widen ha (le_max_left _ _)) (widen hb (le_max_right _ _)) rfl
  refine ⟨c,hc,hd.div_const _,(he.div_const _).congr fun n => ?_⟩
  have hs : Sound P.model (max (b^d) (b^m)) :=
    ⟨ha.1.grow (le_max_left _ _),hb.1.grow (le_max_right _ _),routes_sym _⟩
  simp only [residual,remaining,Profile.posteriorEntropy,
    fun e => (net_chan hs (n:=n) (tag:=P.tag) e).out_test (iid P.model.prior n) entropy_ct]
end Codes.Compare
