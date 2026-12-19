module
public import ModuleSAT.TwoScalar

@[expose] public section
namespace ModuleSAT.TwoForm
open Real Finset Filter Topology
noncomputable section

variable {F G : Type} [AddCommGroup F] [AddCommGroup G] [Fintype F] [Fintype G]
  {p : Dist (G →+ F)} {μ ν : Law G} {k : ℕ} {t u : ℝ}

theorem scalar.depend (h : scalar F) (ht : 0 ≤ t) (he : z p μ = z p ν) :
    update (iid p k) t 0 μ = update (iid p k) t 0 ν := by
  apply upper_ext
  intro S
  have hn : hit S ⊤ = 0 := drop (not_not.mpr le_top)
  rw [update,update,site_above (rates_nn _ ht le_rfl _),site_above (rates_nn _ ht le_rfl _),
    rates,rates,zero_add,zero_add,charge_scale,charge_scale,h.arrivals _ _ _ _ hn,
    h.arrivals _ _ _ _ hn,he]

def coin (hu : u ∈ Set.Icc (0:ℝ) 1) (μ ν : Law G) : Law G :=
  (toss hu).mix fun b => if b then μ else ν

theorem coin_E (hu : u ∈ Set.Icc (0:ℝ) 1) (μ ν : Law G) (f : Rate G) :
    (coin hu μ ν).E f = u * μ.E f + (1-u) * ν.E f := by
  rw [coin,Dist.mix_E]
  simp [Dist.E,toss]

theorem coin_z (hu : u ∈ Set.Icc (0:ℝ) 1) (p : Dist (G →+ F)) (μ ν : Law G) :
    z p (coin hu μ ν) = u*z p μ+(1-u)*z p ν := by
  simp only [z,chance,Dist.prod_E,coin_E,Dist.add,Dist.left]

theorem z_bot (p : Dist (G →+ F)) : z p (point ⊥) = 1 := by
  simp [z,chance,Dist.prod_E,blank,mask]

theorem z_top [Nontrivial F] (hp : AllOnto p) : z p (point ⊤) = 0 := by
  rw [z,chance,Dist.prod_E]
  refine Eq.trans ?_ (p.const 0)
  apply eq_on_pos
  intro a ha
  rw [point_E]
  exact drop (show ¬blank (a,⊤) by
    change ¬ (⊤ : AddSubgroup G).map a = ⊥
    rw [AddSubgroup.map_top_of_surjective _ (hp a ha)]
    exact top_ne_bot)

theorem interpolate [Nontrivial F] (hp : AllOnto p) (ν : Law G) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    ∃ μ, z p μ = u ∧ (Below μ ν ∨ Below ν μ) := by
  rcases lt_trichotomy u (z p ν) with h|h|h
  · have hz := hu.1.trans_lt h
    have hc : u/z p ν ∈ Set.Icc (0:ℝ) 1 :=
      ⟨div_nonneg hu.1 hz.le,div_le_one_of_le₀ h.le hz.le⟩
    refine ⟨coin hc ν (point ⊤),?_,.inr ?_⟩
    · rw [coin_z,z_top hp,mul_zero,add_zero,div_mul_cancel₀ _ hz.ne']
    intro f hf
    rw [coin_E,point_E]
    have he := (ν.mono fun i => hf (show i ≤ ⊤ from le_top)).trans_eq (ν.const _)
    linarith [mul_nonneg (sub_nonneg.mpr hc.2) (sub_nonneg.mpr he)]
  · exact ⟨ν,h.symm,.inl (.rfl _)⟩
  have hz := h.trans_le hu.2
  have hc : (1-u)/(1-z p ν) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hz.le),
      div_le_one_of_le₀ (by linarith) (by linarith)⟩
  refine ⟨coin hc ν (point ⊥),?_,.inl ?_⟩
  · rw [coin_z,z_bot]
    linarith [div_mul_cancel₀ (1-u) (sub_pos.mpr hz).ne']
  intro f hf
  rw [coin_E,point_E]
  have he := (ν.const _).symm.trans_le (ν.mono fun i => hf (show ⊥ ≤ i from bot_le))
  linarith [mul_nonneg (sub_nonneg.mpr hc.2) (sub_nonneg.mpr he)]

/-- The order hypothesis for trial ascent costs nothing here.
    Fix the desired scalar parameter, compute the output law, then
    interpolate that law towards one endpoint to reset the parameter. -/
theorem scalar.trial [Nontrivial F] (h : scalar F) (hp : AllOnto p) (ht : 0 ≤ t)
    (hu : u ∈ Set.Icc (0:ℝ) 1) :
    ∃ μ, z p μ = u ∧ score (iid p k) t 0 μ ≤ best (iid p k) t 0 := by
  obtain ⟨ν,hv,_⟩ := interpolate hp (point ⊥) hu
  obtain ⟨μ,hm,hc⟩ := interpolate hp (update (iid p k) t 0 ν) hu
  rw [h.depend ht (hv.trans hm.symm)] at hc
  exact ⟨μ,hm,ModuleSAT.trial ht le_rfl hc⟩

end
end ModuleSAT.TwoForm
