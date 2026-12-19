module
public import ModuleSAT.Rounding

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {M N D R : ℕ → ℕ} {u' v' : ℕ → ℝ}
  {f g : Law G → ℝ}

theorem eventual_line {f : ℕ → ℝ} (h : ∀ᶠ n in atTop, f (n+1) - f n < a) :
    ∃ c : ℝ, ∀ᶠ n in atTop, f n ≤ n*a + c := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  refine ⟨f N-N*a,eventually_atTop.2 ⟨N,?_⟩⟩
  intro n hn
  induction n,hn using Nat.le_induction with
  | base => linarith
  | succ n he ih =>
    rw [Nat.cast_succ]
    linarith [hN n he]

section
variable [NeZero n]

theorem rankMean_steps (w : Marks G F k) (m j : ℕ) :
    rankMean w n (m+j) ≤ rankMean w n m ∧
    rankMean w n m - rankMean w n (m+j) ≤ j * log (Nat.card F) := by
  rw [rankMean,rankMean,copies_add]
  refine ⟨(join_below _ _).size,copies_cost _ _ ?_ j⟩
  exact fun L => (row_upper w L).trans (gain_le w _)

theorem rankMean_diff (w : Marks G F k) (m j : ℕ) :
    rankMean w n m - rankMean w n j ≤ |(m:ℝ) - j| * log (Nat.card F) := by
  rcases le_total m j with h|h
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
    simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) l)] using (rankMean_steps (n := n) w m l).2
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  exact (sub_nonpos.mpr (rankMean_steps (n := n) w j l).1).trans
    (mul_nonneg (abs_nonneg _) (group_nn _))

theorem rankMean_adjusted (w : Marks G F k) (ht : 0 ≤ t) (m : ℕ) :
    rankMean w n m ≤ adjusted w t n + (log (Nat.card F) * (k+1:ℝ)) +
      spanAt n * log (Nat.card G) + |(m:ℝ)-countAt t n| * log (Nat.card F) := by
  have hh := smooth_cost (copies (rowCut w n) (countAt t n)) (spanAt n)
  change rankMean w n (countAt t n) - (yard w n (countAt t n) (spanAt n)).E hsize ≤ _ at hh
  have he : |frac t n * sampleGain w t n| ≤ (log (Nat.card F) * (k+1:ℝ)) := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (count_round ht n)).trans (view_size w _ _ _ (gain_tame w))
  unfold adjusted
  rw [volume_eq]
  linarith [(abs_le.mp he).1,rankMean_diff (n := n) w m (countAt t n)]

end

theorem rank_upper (w : Marks G F k) (h : Density M t) (hu : best w t 0 < a) :
    ∀ᶠ n in atTop, rankMean w (n+1) (M n) / (n+1:ℝ) < a := by
  obtain ⟨b,hb,hb'⟩ := exists_between hu
  obtain ⟨c,hc⟩ := eventual_line (adjusted_increment w h.nonneg hb)
  have he : Tendsto (fun n : ℕ => ((c+(log (Nat.card F) * (k+1:ℝ)))/(n+1:ℝ)) +
        (spanAt (n+1):ℝ)/(n+1:ℝ) * log (Nat.card G) +
        |(M n:ℝ)/(n+1:ℝ) - (countAt t (n+1):ℝ)/(n+1:ℝ)| * log (Nat.card F))
      atTop (𝓝 0) := by
    have hz : Tendsto (fun n : ℕ => (c+(log (Nat.card F) * (k+1:ℝ)))/(n+1:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_mono
        (fun n : ℕ => show (n:ℝ) ≤ n+1 from by simp) tendsto_natCast_atTop_atTop)
    have h1 := (tendsto_add_atTop_iff_nat 1).2 (show Tendsto _ _ _ from span_thin.sparse)
    have h2 := (tendsto_add_atTop_iff_nat 1).2 (show Tendsto _ _ _ from count_density h.nonneg)
    simp only [Nat.cast_succ] at h1 h2
    simpa only [zero_mul,add_zero,sub_self,abs_zero] using
      (hz.add (h1.mul_const (log (Nat.card G)))).add
        ((h.next.sub h2).abs.mul_const (log (Nat.card F)))
  filter_upwards [he.eventually_lt_const (sub_pos.mpr hb'),(tendsto_add_atTop_nat 1).eventually hc]
    with n hn hm
  have hp : (0:ℝ) < n+1 := by positivity
  rw [← sub_div,abs_div,abs_of_pos hp,div_mul_eq_mul_div,div_mul_eq_mul_div,
    ← add_div,← add_div,div_lt_iff₀ hp] at hn
  rw [Nat.cast_succ] at hm
  rw [div_lt_iff₀ hp]
  linarith [rankMean_adjusted (n := n+1) w h.nonneg (M n)]

theorem rank_limit (w : Marks G F k) (h : Density M t) :
    Tendsto (fun n => rankMean w (n+1) (M n) / (n+1:ℝ)) atTop (𝓝 (best w t 0)) :=
  tendsto_order.mpr ⟨fun _ ha => rank_lower w h ha,fun _ ha => rank_upper w h ha⟩

end
end ModuleSAT

