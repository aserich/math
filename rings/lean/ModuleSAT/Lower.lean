module
public import ModuleSAT.Scale

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {M N D R : ℕ → ℕ} {u' v' : ℕ → ℝ}

def radius (G F : Type) [AddCommGroup G] [AddCommGroup F] [Finite G] [Finite F]
    (ε : ℝ) (M : ℕ → ℕ) (n : ℕ) :=
  n * log (Nat.card G) / ε * log (Nat.card G)^2 + M n * log (Nat.card F)^2

theorem radius_limit (G F : Type) [AddCommGroup G] [AddCommGroup F] [Finite G] [Finite F]
    (h : Density M t) (ε : ℝ) :
    Tendsto (fun n => radius G F ε M n / n) atTop
      (𝓝 (log (Nat.card G) / ε * log (Nat.card G)^2 + t * log (Nat.card F)^2)) := by
  refine (tendsto_const_nhds.add ((show Tendsto _ _ _ from h).mul_const _)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [radius,add_div]
  rw [mul_div_right_comm (M n:ℝ),mul_div_right_comm (_/ε),div_right_comm,
    mul_div_cancel_left₀ _ (show (n:ℝ) ≠ 0 by positivity)]

theorem slack_limit (G F : Type) [AddCommGroup G] [AddCommGroup F] [Finite G] [Finite F]
    (k : ℕ) (h : Density M t) (hd : Density D ε) (hl : Density R (ε^2)) (he : 0 < ε) :
    Tendsto (fun n => slack G k (radius G F ε M n) (D n) (R n)) atTop
      (𝓝 (k * (Fintype.card (AddSubgroup G) * (ε * log (Nat.card G))))) := by
  have hh : Tendsto (fun n => (radius G F ε M n + D n * log (Nat.card G)^2)/n)
      atTop (𝓝 (log (Nat.card G) / ε * log (Nat.card G)^2 +
        t * log (Nat.card F)^2 + ε * log (Nat.card G)^2)) := by
    refine ((radius_limit G F h ε).add ((show Tendsto _ _ _ from hd).mul_const _)).congr ?_
    intro n
    simp only [add_div]
    ring
  have hs := ratios (g := fun n => (R n:ℝ)) (sublinear_sqrt hh) hl (by positivity)
  have hr := ratios (f := fun n => (R n:ℝ)) hl (density_plus_one hd) he.ne'
  have hz := (tendsto_const_nhds (x := (k:ℝ) * log (Nat.card G))).div_atTop
    (tendsto_atTop_mono (f := fun n => (D n:ℝ)) (g := fun n => (D n:ℝ)+1)
      (fun _ => le_add_of_nonneg_right zero_le_one) (tendsto_natCast_atTop_atTop.comp (hd.grows he)))
  have hk := ((hr.mul_const (log (Nat.card G))).add (hs.const_mul 2))
  rw [sq ε, mul_div_cancel_right₀ _ he.ne',zero_div,mul_zero,add_zero] at hk
  have hv := ((hk.const_mul (Fintype.card (AddSubgroup G):ℝ)).const_mul (k:ℝ)).add (hz.const_mul (k:ℝ))
  rw [mul_zero,add_zero] at hv
  refine hv.congr fun n => ?_
  simp only [slack,deviation,fog]
  ring

def lowerError (G : Type) [AddCommGroup G] [Finite G] (k : ℕ) (t ε : ℝ) :=
  ε * log (Nat.card G) + t * (k * ε +
    k * (Fintype.card (AddSubgroup G) * (ε * log (Nat.card G))))

theorem lower_rate (w : Marks G F k) (h : Density M t) (he : 0 < ε)
    (hu : a < best w t 0 - lowerError G k t ε) :
    ∀ᶠ n in atTop, a < rankMean w (n+1) (M n) / (n+1:ℝ) := by
  have hd := count_density he.le
  have hl := count_density (sq_nonneg ε)
  have hg := slack_limit G F k h hd hl he
  have hh := ((tendsto_natCast_div_add_atTop (1:ℝ)).mul (best_density w h)).sub
    ((hd.next.mul_const (log (Nat.card G))).add (h.next.mul (hg.const_add (k*ε))))
  rw [one_mul] at hh
  filter_upwards [hh.eventually_const_lt hu,eventually_gt_atTop 0,
    (hl.grows (sq_pos_of_pos he)).eventually (eventually_gt_atTop 0)] with n hn hn' hr
  have hc := finite_lower (n := n+1) (m := M n) w (countAt ε n)
    (show (0:ℝ) < n from by positivity) (by simp) he hr
    (le_refl (radius G F ε M n))
  refine lt_of_lt_of_le hn ?_
  rw [le_div_iff₀ (by positivity)]
  field_simp
  linarith

theorem rank_lower (w : Marks G F k) (h : Density M t) (hu : a < best w t 0) :
    ∀ᶠ n in atTop, a < rankMean w (n+1) (M n) / (n+1:ℝ) := by
  have hc : Continuous (fun ε => best w t 0 - lowerError G k t ε) := by
    unfold lowerError
    fun_prop
  have he : Tendsto (fun ε => best w t 0 - lowerError G k t ε) (𝓝[>] 0) (𝓝 (best w t 0)) := by
    simpa [lowerError] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  obtain ⟨ε,hε,he'⟩ := ((he.eventually_const_lt hu).and (show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε
    from self_mem_nhdsWithin)).exists
  exact lower_rate w h he' hε

end
end ModuleSAT

