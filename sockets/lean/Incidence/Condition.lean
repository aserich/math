import Incidence.Measurable
import SimpleLimit
open Selection Real Sockets Finset Filter Topology
noncomputable section
namespace Codes.Simple
open Codes.Compare
variable {Y Q S : Type} [DecidableEq Y] [Fintype Q] [Fintype S]
    {d m k : ℕ} {a b c : ℝ} {M : Model S Q k} {P : Profile Q Y d m k} {tag : Fin k → Y}


/-- Pin down the entropy at each individual matching, approximating to
O(1/n) per channel. This gives a dimension-independent bound on the swaps. -/
theorem arbitrary_swap (l : Approximable M.localObs b) (r : Approximable M.factor b)
    (ht : M.routing = routes tag) (n : ℕ) :
    SwapBound (onWire (n:=n) (tag:=tag) M) (2 * (8*roof k (max b (Fintype.card S : ℝ))) + 8) := by
  let δ : ℝ := 1/(n+1:ℝ)
  have he : 0 < δ := by unfold δ;positivity
  have hs : Sound M b := ⟨l.1,r.1,ht.symm ▸ routes_sym tag⟩
  obtain ⟨U,hu,_,hg⟩ := l.2 δ he
  obtain ⟨W,hw,_,hf⟩ := r.2 δ he
  let M' := Sockets.modify M U W
  have lr : Ready M' tag (max b (Fintype.card S : ℝ)) :=
    ⟨hu.wider (le_max_left _ _),hw.wider (le_max_left _ _),le_max_right _ _,ht⟩
  have heq (e : Design n tag) : |onWire M' e - onWire M e| ≤ 4 := by
    refine (entropy_close (net_chan (hs.modify hu.toChan hw.toChan) e) (net_chan hs e)
      (iid M.prior n) (node_change hg hf hs hu.toChan hw.toChan e)).trans ?_
    have : ((n:ℝ) + 1) * δ = 1 := by unfold δ; field_simp
    linarith
  intro e z x y h
  have he1 := abs_le.mp (swap_bound lr n e z x y h)
  have he2 := abs_le.mp (heq (e * trade h * z))
  have he3 := abs_le.mp (heq (e * z))
  rw [abs_le]
  constructor <;> linarith only [he1,he2,he3]

/-- Simple incidence graphs, including the heterogeneous measurable
site and factor channels of the separated formulation. -/
theorem profile_measurable [Nonempty Q] (h : P.Separated b)
    (l : ∀ i, Approximable (P.obs i) b) (r : ∀ j, Approximable (P.fac j) b) :
    ∃ c, IsGreatest {z | ∃ μ, P.step 1 μ = μ ∧ P.uncertainty 1 μ = z} c ∧
        Tendsto P.posteriorEntropy atTop (𝓝 c) ∧
        Tendsto (fun n => average (simple P.tag P.home P.check n)
          (onWire P.model) / n / d) atTop (𝓝 c) := by
  obtain ⟨c,hc,_,he⟩ := profiles P h.ge l r
  have ha := row h.ge l
  have hb := stacked h.ge r
  have hl := widen ha (le_max_left _ (b^m))
  have hr := widen hb (le_max_right (b^d) _)
  obtain ⟨z,hz,_,hlm⟩ := measurable_limit (M:=P.model) (tag:=P.tag) hl hr rfl
  have hs := transfer (exp_pos _) _ (eventually_positive P.tag P.home P.check)
    (fun n => onWire (n:=n) P.model)
    (arbitrary_swap (M:=P.model) hl hr rfl) hlm
  have hu : z = c := by
    obtain ⟨x,hx,hx',u⟩ := hz
    obtain ⟨y,hy,hy',v⟩ := hc
    exact le_antisymm (by rw [← hx'];exact v _ hx) (by rw [← hy'];exact u _ hy)
  refine ⟨_,h.separated_maximum ⟨zero_le_one,le_rfl⟩ hc,?_,?_⟩ <;>
    rw [← h.price,← add_div]
  · exact he
  · rw [← hu]
    exact hs.div_const _
end Codes.Simple
