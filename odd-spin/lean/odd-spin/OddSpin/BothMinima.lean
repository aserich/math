module
public import OddSpin.BorelSite
public import OddSpin.SelectedPressure
public import OddSpin.FinitePrefix

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Statement
noncomputable section
open OddSpin.Moment OddSpin.Physical OddSpin.Layer OddSpin.Tree OddSpin.Literal

/-! # The two optimizations on a single moment domain

The trial values use finite lists of levels and Borel functions of
independent uniforms. Their infimum need not be attained at any given
finite depth. The completed graph of moments *does* have a minimum. -/

variable {a b : ℝ} {p : ℕ}

def allValues (p : ℕ) (b a : ℝ) : Set ℝ :=
  {j | ∃ x ∈ domain, game (p-1) (p*b^2) a (S (p*b^2) a) x (x^(p-1)) = j}

theorem fixed_subset (p : ℕ) (b a : ℝ) : fixedValues p b a ⊆ allValues p b a := by
  rintro _ ⟨x,hx,_,rfl⟩
  exact ⟨x,hx,rfl⟩

lemma sample_value {x : Box forest} {X : Literal.Trial} (h : RepresentsBox X x)
    (hp : 2 ≤ p) (b : ℝ) (ha : Tiny a) :
    x ∈ domain ∧ Literal.J X p b a =
      game (p-1) (p*b^2) a (S (p*b^2) a) x (x^(p-1)) := by
  constructor
  · obtain ⟨s,_,rfl⟩ := h
    exact borel_mem (X.ladder.ordered le_rfl) s
  · obtain _|k := p
    · omega
    exact mesh_identity h ha (by omega : 0 < k) rfl

lemma diagonal_limit {u : ℕ → Box forest} {x : Box forest} (hp : 2 ≤ p) (b : ℝ)
    (ha : Tiny a) (hu : ∀ j, u j ∈ domain) (hx : x ∈ domain) (h : Approaches u x) :
    Tendsto (fun j => game (p-1) (p*b^2) a (S (p*b^2) a) (u j) ((u j)^(p-1)))
      atTop (𝓝 (game (p-1) (p*b^2) a (S (p*b^2) a) x (x^(p-1)))) :=
  star_game_limit (by positivity) ha _ hu (fun j => domain_pow (hu j) _ (by omega)) hx
    (domain_pow hx _ (by omega)) h (app_power (fun j => (hu j).1) hx.1 h _)

/-- Both directions are needed. A minimizing sequence of uniform
trials has a compact limit. Conversely every limiting diagonal cost is
approached by costs of uniform trials. -/
theorem unrestricted_is_least (p : ℕ) (hp : 2 ≤ p) (b : ℝ) (ha : Tiny a) :
    IsLeast (allValues p b a) (Literal.unrestricted p b a) := by
  have hb := Literal.lower_bound (p:=p) (by omega) b
    (small_fan ha (m:=1/2) (by constructor <;> norm_num))
  constructor
  · let Q : Literal.Trial := ⟨[],by simp,fun _ => 0,measurable_const,fun _ => by simp⟩
    obtain ⟨u,_,ht,hu⟩ := exists_seq_tendsto_sInf (S:=Set.range (fun X => Literal.J X p b a)) ⟨_,Q,rfl⟩ hb
    choose X hX using hu
    choose z hz hr using fun j => represents_box (X j)
    obtain ⟨x,hx,φ,hφ,h⟩ := domain_compact z hz
    refine ⟨x,hx,tendsto_nhds_unique (diagonal_limit hp b ha (fun j => hz (φ j)) hx h) ?_⟩
    refine (ht.comp hφ.tendsto_atTop).congr' (Eventually.of_forall fun j => ?_)
    exact (hX (φ j)).symm.trans (sample_value (hr _) hp b ha).2
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨X,z,hr,ht⟩ := (closure_iff hx.1 hx.2.1).mp hx
    have hz := fun j => (sample_value (hr j) hp b ha).1
    have h := (mean_square_iff (fun j => (hz j).1) hx.1).mp ht
    apply ge_of_tendsto (diagonal_limit hp b ha hz hx h)
    filter_upwards with j
    rw [←(sample_value (hr j) hp b ha).2]
    exact ciInf_le hb _

/-- At each odd arity the infimum over arbitrary marks is the minimum
over all compact trials. The limit of graph pressures is the minimum of
the *same* functional with the cavity constraint, strictly larger. -/
theorem separation_of_minima (p : ℕ) (hp : Odd p) (h₃ : 3 ≤ p) :
    ∃ b > (0:ℝ), ∀ᶠ a : ℝ in 𝓝[>] 0,
      a ∈ Set.Ioo (0:ℝ) 1 ∧ 0 < b^2/a^2 ∧ 0 < Real.artanh a ∧
      ∃ f : ℝ, Tendsto (normalized p (b^2/a^2) (Real.artanh a)) atTop (𝓝 f) ∧
        IsLeast (fixedValues p b a) f ∧
        IsLeast (allValues p b a) (Literal.unrestricted p b a) ∧
        Literal.unrestricted p b a < f := by
  obtain ⟨b,hb,h⟩ := fixed_point_separation p hp h₃
  refine ⟨b,hb,?_⟩
  filter_upwards [h,tiny_eventually] with a hs ha
  obtain ⟨hm,hd,hβ,f,hf,hl,hgap⟩ := hs
  exact ⟨hm,hd,hβ,f,hf,hl,unrestricted_is_least p (by omega) b ha,hgap⟩

end
end OddSpin.Statement

