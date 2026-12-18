module
public import UE.LocalCount

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {k n m l j : ℕ} {a c b p s y z ε δ : ℝ}
variable {V A C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype A] [DecidableEq A] {x : Table V m k} {r : Link m k → C} {z' : V → A}
open scoped Classical


omit [DecidableEq C] [DecidableEq A] in
theorem right_props {P : Fin m → Row A k → Prop} {h : C × A → ℕ}
    (y : ↥(rightSet r P h)) : (∀ e, P e (y.val e)) ∧ Counts (rightLabel r y.val) h := by
  have ht := y.property
  simp only [rightSet,mem_filter,mem_univ,true_and] at ht
  exact ht

/- For a fixed variable labeling, splitting the matching by its forced
slot assignment is a bijection, not just an injection. -/
omit [Fintype V] [DecidableEq V] in
theorem valid_chance_eq {h : C × A → ℕ} (hh : Counts (colored x r z') h)
    (P : Fin m → Row A k → Prop) :
    chance (orbit r) (fun g => valid P (shuffle x g.val) z') =
      ∑ y : ↥(rightSet r P h),
        (Fintype.card (Match (rightLabel r y.val) (colored x r z')):ℝ) /
          Fintype.card (Match r r) := by
  let G := {g : Match r r // valid P (shuffle x g.val) z'}
  let H := Σ y : ↥(rightSet r P h), Match (rightLabel r y.val) (colored x r z')
  let f (g : G) : H :=
    ⟨⟨across x z' g.val.val, right_mem g.val hh g.property⟩,g.val.val,agree_color x r z' g.val⟩
  have hf : Function.Injective f := by
    intro g i he
    exact Subtype.ext (Subtype.ext (congrArg (fun y : H => y.2.val) he))
  have hs : Function.Surjective f := by
    rintro ⟨⟨y,hy⟩,⟨g,hg⟩⟩
    have hu : across x z' g = y := by
      funext i j
      exact congrArg Prod.snd (hg (i,j))
    subst y
    let u : Match r r := ⟨g,fun i => congrArg Prod.fst (hg i)⟩
    have hv : valid P (shuffle x u.val) z' := by
      change ∀ e, P e (across x z' u.val e)
      exact (right_props (r := r) (P := P) (h := h) ⟨_,hy⟩).1
    exact ⟨⟨u,hv⟩,rfl⟩
  rw [chance,orbit_E,mask_count,← Finset.sum_div,← Nat.cast_sum,← Fintype.card_sigma]
  exact congrArg (fun n : ℕ => (n:ℝ)/Fintype.card (Match r r))
    (Fintype.card_congr (Equiv.ofBijective f ⟨hf,hs⟩))

/-- Exact profile identity, including infeasible histograms and empty fibers. -/
theorem profile_identity (r : Link m k → C) (x : Table V m k)
    (P : Fin m → Row A k → Prop) (h : A → ℕ) (u : C × A → ℕ) :
    (∑ z ∈ leftSet (flat x) r h u, chance (orbit r) fun g => valid P (shuffle x g.val) z) =
      (leftSet (flat x) r h u).card * (rightSet r P u).card * wiringRatio u := by
  let L := leftSet (flat x) r h u
  let D := rightSet r P u
  rw [← L.sum_attach]
  have hc (z : ↥L) (y : ↥D) :
      (Fintype.card (Match (rightLabel r y.val) (colored x r z.val)):ℝ) /
          Fintype.card (Match r r) = wiringRatio u :=
    compatible (right_props y).2 (mem_filter.mp z.property).2.2
  have hs (z : ↥L) :
      chance (orbit r) (fun g => valid P (shuffle x g.val) z.val) =
        D.card * wiringRatio u := by
    rw [valid_chance_eq (x := x) (r := r) (z' := z.val)
       (h := u) (mem_filter.mp z.property).2.2]
    simp only [hc,sum_const,card_univ,nsmul_eq_mul,Fintype.card_coe,D]
  rw [sum_congr rfl (fun z _ => hs z)]
  simp [L,D,mul_assoc]


variable [Nonempty V] [Nonempty A]

def relativeToUniform (θ : UE.Dist A) : ℝ :=
  ∑ a, θ a * log (Fintype.card A * θ a)

omit [DecidableEq V] in
theorem deficit_KL (z : V → A) :
    deficit (hist z) = Fintype.card V * relativeToUniform (empirical z) := by
  let θ := empirical z
  have ht (a) : θ a * log (Fintype.card A * θ a) =
      θ a * log (Fintype.card A) + θ a * log (θ a) := by
    by_cases h : θ a = 0
    · simp [h]
    rw [log_mul (by positivity) h,mul_add]
  rw [deficit_hist,mul_comm,relativeToUniform]
  change _ = _ * (∑ a, θ a * log (Fintype.card A * θ a))
  simp only [ht,sum_add_distrib,← Finset.sum_mul,θ.property.2,one_mul]
  rfl

theorem slice_KL (x : Table V m k) (d : Market k) (P : Fin m → Row A k → Prop)
    (fee : Fin m → ℝ) (hp : ∀ e, Charged (P e) (fee e)) (z : V → A) :
    (∑ u ∈ univ.filter (fun u => profile x (d.record x) u = profile x (d.record x) z),
      chance (orbit (d.record x)) fun g => valid P (shuffle x g.val) u) ≤
    exp (baseline A (Fintype.card V) m - (1-d.b)*(Fintype.card V * relativeToUniform (empirical z)) +
      d.bill x*log (Fintype.card A) + ∑ e, fee e +
      ((Fintype.card A:ℝ)+Fintype.card d.Color*(Fintype.card A*(2+log (((m*k:ℕ):ℝ)+1))))) := by
  have hh := conditional (flat x) (d.record x) (d.record x) d.weight
    d.weight_nn (d.weight_one x) (idMatch _) d.b d.hb.2 P fee hp
    (hist z) (hist (colored x (d.record x) z)) (hist_total _)
  rw [d.excess_eq,Fintype.card_fin,deficit_KL] at hh
  refine (profile_sum _ _ _ _).trans (hh.trans (exp_le_exp.mpr ?_))
  unfold baseline
  linarith only [error_limit (d.record x) x z,
    mul_nonneg d.hb.1 (Nat.cast_nonneg (α := ℝ) (Fintype.card A))]

/-- Lemma 13 with full KL and explicit logarithmic remainder, allowing
arbitrary predicates on the designated inactive set. -/
theorem type_cost (x : Table V m k) (d : Market k) (P : Fin m → Row A k → Prop)
    (I : Finset (Fin m)) (hp : ∀ e ∉ I, Single (P e)) (θ : UE.Dist A) :
    (orbit (d.record x)).E (fun g =>
      restricted P (fun z => empirical z = θ) (shuffle x g.val)) ≤
    exp (((Fintype.card V:ℝ)-m+I.card+d.bill x) * log (Fintype.card A) -
      (1-d.b)*Fintype.card V * relativeToUniform θ + tariff A d (Fintype.card V) m) := by
  let R (u : V → A) := chance (orbit (d.record x)) fun g => valid P (shuffle x g.val) u
  let fee (e : Fin m) := if e ∈ I then log (Fintype.card A) else 0
  have hh : ∀ e, Charged (P e) (fee e) := by
    intro e
    unfold fee
    split
    · exact Or.inr le_rfl
    · exact Or.inl ⟨hp e (by assumption),le_rfl⟩
  have he := categories (profile x (d.record x)) (fun z => empirical z = θ) R
    (fun _ => chance_nn _ _)
    (exp_pos (baseline A (Fintype.card V) m - (1-d.b)*(Fintype.card V * relativeToUniform θ) +
      d.bill x*log (Fintype.card A) + ∑ e, fee e +
      ((Fintype.card A:ℝ)+Fintype.card d.Color*(Fintype.card A*(2+log (((m*k:ℕ):ℝ)+1)))))).le
    (fun z hz => by rw [← hz]; exact slice_KL x d P fee hh z)
  have hi : (orbit (d.record x)).E (fun g =>
      restricted P (fun z => empirical z = θ) (shuffle x g.val)) =
       ∑ z, mask (empirical z = θ) * R z := by
    simp only [restricted,Dist.sum,Dist.left,R,chance]
  rw [hi]
  refine he.trans_eq ?_
  have hfee : ∑ e, fee e = I.card * log (Fintype.card A) := by
    simp [fee]
  rw [key_cost,← exp_add,hfee]
  unfold tariff ceilingCost baseline
  congr 1
  ring

end
end UE
