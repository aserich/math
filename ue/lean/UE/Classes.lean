module
public import UE.Sprinkle

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
  {k n m l j h D : ℕ} {a b c t r p s ε δ : ℝ}
variable {F G : Board V} {S T : Finset V}
variable {P : UE.Dist V} {R : UE.Dist (Row V k)}
  {x : Table V m k} {y : Config V j}
variable {A : Type} [Fintype A] {L : UE.Dist A} {U : A → UE.Dist V}
  {D' R' : UE.Dist (Row V k)}
variable [DecidableEq A] {z : V → A}

variable [Nonempty V]

def empirical (z : V → A) := (uniformLaw V).image z

omit [DecidableEq V] in
theorem empirical_apply (z : V → A) (a) :
    empirical z a = hist z a / (Fintype.card V:ℝ) := by
  have he : empirical z a = (uniformLaw V).E (fun v => mask (z v = a)) := rfl
  rw [he,uniformLaw,Dist.uniform_E,hist_cast]

omit [DecidableEq V] in
theorem empirical_count (z : V → A) (a) :
    empirical z a * Fintype.card V = hist z a := by
  rw [empirical_apply, div_mul_cancel₀ _ (by positivity)]

def members (z : V → A) (a : A) (h : 0 < empirical z a) : UE.Dist V := by
  have hp : (0:ℝ) < hist z a := by rw [← empirical_count]; positivity
  refine ⟨fun v => mask (z v = a) / hist z a, fun v =>
    div_nonneg (mask_nn _) hp.le,by rw [← Finset.sum_div,← hist_cast,div_self hp.ne']⟩

omit [DecidableEq V] in
theorem members_flat {a} (h : 0 < empirical z a) : Flat (members z a h) (hist z a) := by
  have hp : (0:ℝ) < hist z a := by rw [← empirical_count]; positivity
  refine ⟨by exact_mod_cast hp,fun v => ?_⟩
  change mask (z v=a) / (hist z a:ℝ) = 0 ∨ _
  by_cases hv : z v = a
  · right
    change mask (z v=a) / (hist z a:ℝ) = _
    rw [keep hv,one_div]
  exact Or.inl (by rw [drop hv,zero_div])

omit [DecidableEq V] in
theorem members_in {a} (h : 0 < empirical z a) (v) : 0 < members z a h v → z v = a := by
  change 0 < mask (z v=a) / (hist z a:ℝ) → _
  by_contra! hh
  simp [drop hh.2] at hh

omit [DecidableEq V] in
theorem members_disintegrate {a} (h : 0 < empirical z a) (f : V → ℝ) :
    (uniformLaw V).E (fun v => mask (z v = a)*f v) =
      empirical z a * (members z a h).E f := by
  rw [← Dist.left]
  apply sum_congr rfl
  intro v _
  change (Fintype.card V:ℝ)⁻¹ * _ =
    mask (z v=a) / (hist z a:ℝ) * (empirical z a * f v)
  rw [← empirical_count]
  field_simp

omit [DecidableEq V] in
theorem members_average (h : ∀ a, 0 < empirical z a) (f : V → ℝ) :
    (empirical z).E (fun a => (members z a (h a)).E f) =
      (uniformLaw V).E f := by
  change (∑ a, empirical z a * (members z a (h a)).E f) = _
  simp_rw [← members_disintegrate]
  rw [← Dist.sum _ univ (fun v a => mask (z v = a)*f v)]
  simp [mask_def,ite_mul]

theorem big_color (h : ∀ a, 0 < empirical z a) (S : Finset V) :
    ∃ a, rateIn (uniformLaw V) S ≤ rateIn (members z a (h a)) S := by
  have hh : Nonempty A := Nonempty.map z inferInstance
  obtain ⟨a,_,ha⟩ := exists_max_image univ
    (fun a => rateIn (members z a (h a)) S) univ_nonempty
  refine ⟨a,?_⟩
  unfold rateIn
  rw [← members_average h,← (empirical z).const ((members z a (h a)).E _)]
  exact Dist.mono _ fun b => ha b (mem_univ _)

theorem members_wide [Nonempty A] (h : ∀ a, 0 < empirical z a) (ht : 0 ≤ t) (k : ℕ) :
    Wide (coalition (uniformLaw A) (fun a => members z a (h a)) k)
      t ((Fintype.card A:ℝ)⁻¹*t^k) := by
  intro S hs
  obtain ⟨a,ha⟩ := big_color h S
  have ht' : t ≤ rateIn (members z a (h a)) S := by
    refine le_trans ?_ ha
    rw [uniformLaw,mass_unif,le_div_iff₀ (by positivity)]
    exact hs
  rw [coalition_inside]
  let f (b) := (uniformLaw A) b * rateIn (members z b (h b)) S ^ k
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht ht' k) (by positivity))
    (single_le_sum (f := f) (fun b _ => mul_nonneg (Dist.nn _ _)
      (pow_nonneg (rate_mem _ _).1 _)) (mem_univ a))

end
end UE

