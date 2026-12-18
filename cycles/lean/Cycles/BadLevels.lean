module
public import Cycles.Marked

@[expose] public section
namespace Cycles.System
noncomputable section
open Real Filter Topology Finset Smooth
open scoped Classical

variable {b : ℕ} {G : ℕ → System b}
def chance (g : System b) (A : Root b → Prop) := g.sample.avg (bit A)

theorem chance_mono (g : System b) {A B : Root b → Prop}
    (h : ∀ x, A x → B x) : g.chance A ≤ g.chance B := by
  apply Dist.mono
  intro i
  unfold bit
  split
  next ha => rw [ite_eq_left (h _ ha)]
  next => split <;> simp

theorem Marked.compare (h : Marked G) (r : ℕ) (A : Root b → Prop) {δ ε : ℝ}
    (hd : 0 < δ) (he : 0 < ε) :
    ∃ N, ∀ j ≥ N, ∀ k ≥ N, (G j).chance A ≤ (G k).chance (halo r δ A) + ε := by
  obtain ⟨a,ha⟩ := h _ _ (cylinder r δ A hd)
  obtain ⟨N,hn⟩ := Metric.cauchySeq_iff.mp ha.cauchySeq ε he
  refine ⟨N,?_⟩
  intro j hj k hk
  have hm : (G j).chance A ≤ (G j).sample.avg (bump r δ A) :=
    Dist.mono _ (fun i => major r δ A hd _)
  have hm' : (G k).sample.avg (bump r δ A) ≤ (G k).chance (halo r δ A) :=
    Dist.mono _ (fun i => minor r δ A hd _)
  have hh := hn j hj k hk
  rw [Real.dist_eq] at hh
  linarith only [hm,hm',(abs_lt.mp hh).2]

def entries (x : Root b) (r : ℕ) :=
  (x.graph.net.factors r (x.graph.net.var x.root)).biUnion fun a =>
    univ.image (x.graph.mark a).φ

theorem mem_entries {x : Root b} {r : ℕ} {t : ℝ} :
    t ∈ entries x r ↔ ∃ a ∈ x.graph.net.factors r (x.graph.net.var x.root),
      ∃ y, (x.graph.mark a).φ y = t := by simp [entries]

variable {d r : ℕ} {D δ η ε t : ℝ}

theorem entries_bound (H : System b) (hh : H.Admissible d D) (i : H.V) (r : ℕ) :
    (entries ⟨H,i⟩ r).card ≤ (d+1)^r * (b+1)^d := by
  have hc : (H.net.factors r (H.net.var i)).card ≤ (d+1)^r := by
    refine (card_le_card_of_injOn H.net.fac (t := region H.net.adj (H.net.var i) r) ?_ ?_).trans
      (region_size _ _ hh.node_degree _)
    · exact fun _ h => mem_region.mpr (Network.mem_factors.mp h)
    exact fun _ _ _ _ e => Sum.inr.inj e
  have he (a : H.A) (_ : a ∈ H.net.factors r (H.net.var i)) :
      (univ.image (H.mark a).φ).card ≤ (b+1)^d := by
    refine card_image_le.trans ?_
    simp only [card_univ,Fintype.card_fun,Spin,Fintype.card_fin]
    exact Nat.pow_le_pow_right (by omega) (hh.arity a)
  exact (card_biUnion_le_card_mul _ _ _ he).trans (Nat.mul_le_mul_right _ hc)

def hit (r : ℕ) (t η : ℝ) (x : Root b) := ∃ u ∈ entries x r, |u-t| ≤ η

theorem bare_adj (H : System b) : H.bare.adj = H.net.adj := by
  funext x y; cases x <;> cases y <;> rfl

theorem bare_factors (H : System b) (r : ℕ) (i : H.V) :
    H.bare.factors r (H.bare.var i) = H.net.factors r (H.net.var i) := by
  unfold Network.factors; rw [bare_adj]; rfl

theorem hit_grow (x y : Root b) (h : NearMarks r δ x y)
    (hy : hit r t η y) : hit r t (δ+η) x := by
  obtain ⟨R,h,hc⟩ := h
  obtain ⟨u,hu,ht⟩ := hy
  obtain ⟨a,ha,z,rfl⟩ := mem_entries.mp hu
  rw [← bare_factors] at ha
  obtain ⟨a',he⟩ := h.symm.a_fwd ha
  let v := (y.graph.mark a).input z
  have hb := (hc he).2 v
  have hv : (y.graph.mark a).eval v = (y.graph.mark a).φ z := Interaction.eval_input ..
  rw [hv] at hb
  exact ⟨(x.graph.mark a').eval v,mem_entries.mpr ⟨a',by rw [← bare_factors]; exact h.facts.src he,_,rfl⟩,
    (abs_sub_le ..).trans (add_le_add hb ht)⟩

/-- An exceptional threshold has positive limiting frequency in every
neighborhood, at one fixed observation radius. -/
def Bad (G : ℕ → System b) (r : ℕ) (ε t : ℝ) :=
  ∀ η > (0:ℝ), ∀ N, ∃ j ≥ N, ε ≤ (G j).chance (hit r t η)

theorem Bad.eventual (h : Marked G) (hb : Bad G r ε t) (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ k in atTop, ε/2 ≤ (G k).chance (hit r t δ) := by
  obtain ⟨N,hn⟩ := h.compare r (hit r t (δ/2)) (half_pos hd) (half_pos he)
  obtain ⟨j,hj,hj'⟩ := hb _ (half_pos hd) N
  filter_upwards [eventually_ge_atTop N] with k hk
  have hm : (G k).chance (halo r (δ/2) (hit r t (δ/2))) ≤ (G k).chance (hit r t δ) :=
    chance_mono _ (fun x ⟨y,hy,hxy⟩ => by simpa only [add_halves] using hit_grow x y hxy hy)
  linarith only [hm,hn j hj k hk,hj']

theorem separated (S : Finset ℝ) :
    ∃ δ > (0:ℝ), ∀ u ∈ S, ∀ v ∈ S, u ≠ v → 2*δ < |u-v| := by
  let T := (S ×ˢ S).filter (fun p => p.1 ≠ p.2)
  rcases T.eq_empty_or_nonempty with hn|hn
  · refine ⟨1,zero_lt_one,?_⟩
    intro u hu v hv he
    have hm : (u,v) ∈ T := mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,he⟩
    simp [hn] at hm
  obtain ⟨p,hp,hm⟩ := exists_min_image T (fun p => |p.1-p.2|) hn
  have ha := abs_pos.mpr (sub_ne_zero.mpr (mem_filter.mp hp).2)
  refine ⟨|p.1-p.2|/3,by positivity,?_⟩
  intro u hu v hv hne
  exact lt_of_lt_of_le (by linarith : 2*(|p.1-p.2|/3) < |p.1-p.2|)
    (hm (u,v) (mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,hne⟩))

theorem hit_count (S : Finset ℝ) (h : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → 2*δ < |u-v|)
    (x : Root b) (r : ℕ) :
    (∑ t ∈ S, bit (hit r t δ) x) ≤ ((entries x r).card : ℝ) := by
  simp only [bit,sum_boole]
  let A := S.filter (fun t => hit r t δ x)
  have hv (a : A) := (mem_filter.mp a.property).2
  let f : ↥A → ↥(entries x r) := fun a => ⟨(hv a).choose,(hv a).choose_spec.1⟩
  have hf : Function.Injective f := by
    intro a c he
    apply Subtype.ext
    by_contra hn
    have hh := h a (mem_filter.mp a.property).1 c (mem_filter.mp c.property).1 hn
    have h1 : |(f a).val - a.val| ≤ δ := (hv a).choose_spec.2
    have h2 : |(f c).val - c.val| ≤ δ := (hv c).choose_spec.2
    rw [he,abs_sub_comm] at h1
    linarith only [hh,(abs_sub_le a.val (f c).val c.val),h1,h2]
  have he := Fintype.card_le_of_injective _ hf
  simp only [Fintype.card_coe] at he
  exact Nat.cast_le.mpr he
theorem bad_finite (h : Marked G) (hd : ∀ j, (G j).Admissible d D) (r : ℕ) (he : 0 < ε) :
    {t | Bad G r ε t}.Finite := by
  let M := (d+1)^r * (b+1)^d
  obtain ⟨n,hn⟩ := exists_nat_gt ((M:ℝ)/(ε/2))
  replace hn := (div_lt_iff₀ (half_pos he)).mp hn
  by_contra hne
  have hi : Set.Infinite {t | Bad G r ε t} := hne
  obtain ⟨S,hS,hs⟩ := hi.exists_subset_card_eq n
  obtain ⟨δ,hδ,hsep⟩ := separated S
  have ha : ∀ᶠ j in atTop, ∀ t ∈ S, ε/2 ≤ (G j).chance (hit r t δ) :=
    (eventually_all_finset S).2 (fun _ ht => Bad.eventual h (hS ht) he hδ)
  obtain ⟨j,hj⟩ := ha.exists
  apply hn.not_ge
  calc
    _ = ∑ _ ∈ S, ε/2 := by rw [sum_const,nsmul_eq_mul,hs]
    _ ≤ ∑ t ∈ S,(G j).chance (hit r t δ) := sum_le_sum hj
    _ ≤ (M:ℝ) := by
      unfold chance RootSample.avg
      rw [← Dist.sum]
      refine (Dist.mono _ (g := fun _ => (M:ℝ)) ?_).trans_eq (Dist.const ..)
      intro i
      exact (hit_count S hsep _ r).trans (Nat.cast_le.mpr (entries_bound _ (hd j) i r))

def Exceptional (G : ℕ → System b) :=
  ⋃ r : ℕ, ⋃ n : ℕ, {t | Bad G r (1/((n:ℝ)+1)) t}

theorem countable (h : Marked G) (hd : ∀ j, (G j).Admissible d D) :
    (Exceptional G).Countable :=
  Set.countable_iUnion fun r => Set.countable_iUnion fun n =>
    (bad_finite h hd r (by positivity)).countable

theorem threshold (ht : t ∉ Exceptional G) (r : ℕ) (he : 0 < ε) :
    ∃ η > (0:ℝ), ∀ᶠ j in atTop, (G j).chance (hit r t η) ≤ ε := by
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt he
  have h : ¬ Bad G r (1/((n:ℝ)+1)) t :=
    fun hh => ht (Set.mem_iUnion.mpr ⟨r,Set.mem_iUnion.mpr ⟨n,hh⟩⟩)
  unfold Bad at h
  push Not at h
  obtain ⟨η,hη,N,hN⟩ := h
  exact ⟨η,hη,(eventually_ge_atTop N).mono fun j hj => ((hN j hj).trans hn).le⟩

def boundary (S : Finset ℝ) (r : ℕ) (δ : ℝ) (x : Root b) := ∃ t ∈ S, hit r t δ x

theorem chance_union (g : System b) {A B C : Root b → Prop}
    (h : ∀ i, A ⟨g,i⟩ → B ⟨g,i⟩ ∨ C ⟨g,i⟩) :
    g.chance A ≤ g.chance B + g.chance C := by
  unfold chance RootSample.avg
  rw [← Dist.add]
  apply Dist.mono
  intro i
  unfold bit
  split
  next ha =>
    rcases h i ha with hb | hc
    · rw [ite_eq_left (show B (g.sample.atRoot i) from hb)]
      split <;> norm_num
    · rw [ite_eq_left (show C (g.sample.atRoot i) from hc)]
      split <;> norm_num
  next => split <;> split <;> norm_num

theorem thresholds (S : Finset ℝ) (hs : ∀ t ∈ S, t ∉ Exceptional G) (r : ℕ) (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ᶠ j in atTop, (G j).chance (boundary S r δ) ≤ ε := by
  induction S using Finset.induction_on generalizing ε with
  | empty =>
    refine ⟨1,zero_lt_one,Eventually.of_forall fun j => ?_⟩
    simpa [chance,RootSample.avg,bit,boundary] using he.le
  | @insert t S _ ih =>
    obtain ⟨δ,hδ,h⟩ := threshold (hs t (mem_insert_self ..)) r (half_pos he)
    obtain ⟨η,hη,h'⟩ := ih (fun u hu => hs u (mem_insert_of_mem hu)) (half_pos he)
    refine ⟨min δ η, lt_min hδ hη, ?_⟩
    filter_upwards [h,h'] with j hj hj'
    refine (chance_union (G j) (B := hit r t δ) (C := boundary S r η) ?_).trans
      ((add_le_add hj hj').trans_eq (add_halves _))
    rintro i ⟨u,hu,v,hv,he'⟩
    rcases mem_insert.mp hu with rfl|hm
    · exact Or.inl ⟨v,hv,le_trans he' (min_le_left ..)⟩
    exact Or.inr ⟨u,hm,v,hv,le_trans he' (min_le_right ..)⟩

end
end Cycles.System
