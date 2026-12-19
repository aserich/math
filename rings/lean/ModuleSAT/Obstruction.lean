module
public import ModuleSAT.Coverage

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
  {H J : AddSubgroup F}
  {p : Dist (G →+ F)} {K : AddSubgroup G} {α β : G →+ F}
  {Y : G → AddSubgroup F}

def hostile (p : Dist (G →+ F)) (Y : G → AddSubgroup F) (K : AddSubgroup G) :=
  ∃ J, Common p K J ∧ ∀ z, ¬ Y z ≤ J

def frequent (p : Dist (G →+ F)) (Y : G → AddSubgroup F) (η : ℝ) (μ : Law G) :=
  ∃ K, hostile p Y K ∧ η < μ K

theorem simultaneous (p : Dist (G →+ F)) (h : Density M t) (hd : Thin D)
    (hp : ∀ z, 0 < pressure (iid p k) (Y z) t) :
    Negligible (fun δ n => chance (paired (iid p k) (n+1) (M n) (D n))
      (fun z => ∃ x, predicted (iid p k) (Y x) z ≤ δ)) := by
  let : Fintype G := Fintype.ofFinite G
  apply (negligible_sum univ (fun x => positive_test (iid p k) (Y x) h hd (hp x))).mono
  exact fun _ _ => Eventually.of_forall fun _ => chance_boole _ _ _
    (by rintro _ ⟨x,he⟩;exact ⟨x,mem_univ _,he⟩)

/-- The compact set on which every prescribed target has positive
    failure is separated from fixed laws with no obstructing projection. -/
theorem hostile_gap (p : Dist (G →+ F)) (Y : G → AddSubgroup F) (hk : 3 ≤ k)
    (ht : 0 < t) (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ μ, (∀ x, δ ≤ miss (iid p k) (Y x) μ) →
      c ≤ residual (iid p k) t μ + chance μ (hostile p Y) := by
  let w := iid p k
  let A := {μ | ∀ x, δ ≤ miss w (Y x) μ}
  have hh : IsClosed A := by
    simp only [A,Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_le continuous_const (miss_ct _ _)
  apply compact_gap hh ((residual_ct w t).add (Dist.E_ct _))
  intro μ hμ
  rcases (residual_nn w t μ).eq_or_lt with he|he
  · have hf := residual_fixed ht.le he.symm
    obtain ⟨K,J,hc,hK,_,hm⟩ := fixed_group p (by omega : 2 ≤ k) ht hf
    apply add_pos_of_nonneg_of_pos he.le
    apply chance_pos.mpr
    exact ⟨K,hK,J,hc,fun x hx => hd.not_ge ((hμ x).trans_eq ((hm _).mpr hx))⟩
  exact add_pos_of_pos_of_nonneg he (chance_nn _ _)

theorem hostile_small {η : ℝ} (hη : 0 ≤ η) (h : ¬ frequent p Y η μ) :
    chance μ (hostile p Y) ≤ Fintype.card (AddSubgroup G) * η := by
  refine le_trans (sum_le_card_nsmul univ (fun U => μ U * mask (hostile p Y U)) η ?_) ?_
  · intro U _
    by_cases hh : hostile p Y U
    · rw [keep hh,mul_one];exact le_of_not_gt fun he => h ⟨U,hh,he⟩
    rw [drop hh,mul_zero];exact hη
  rw [card_univ,nsmul_eq_mul]

theorem abundant (p : Dist (G →+ F)) (hk : 3 ≤ k) (h : Density M t) (ht : 0 < t)
    (hd : Thin D) (hp : ∀ z, 0 < pressure (iid p k) (Y z) t) :
    Negligible (fun η n => chance (paired (iid p k) (n+1) (M n) (D n))
      (fun z => ¬frequent p Y η (survey z))) := by
  let w := iid p k
  intro ε he
  obtain ⟨δ,hu,hδ⟩ := ((simultaneous p h hd hp _ (half_pos he)).and small_pos).exists
  obtain ⟨c,hc,hc'⟩ := hostile_gap p Y hk ht hδ
  have hh := residual_next w h hd
  simp_rw [← paired_view] at hh
  have hl := test_zero (A := fun _ z => c/2 ≤ residual w t (survey z)) hh
    (half_pos hc) (fun _ _ => residual_nn _ _ _) (fun _ _ _ he => he)
  let N := (Fintype.card (AddSubgroup G):ℝ)
  have he' : Tendsto (fun η : ℝ => N * η) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)) (a := 0))).const_mul N
  filter_upwards [small_pos,he'.eventually_lt_const (half_pos hc)] with η hη hN
  filter_upwards [hu,(show Tendsto _ _ _ from hl).eventually_lt_const (half_pos he)]
    with n hn hm
  refine lt_of_le_of_lt ?_ (lt_of_lt_of_eq (add_lt_add hn hm) (add_halves ε))
  refine le_trans (chance_mono _ ?_) (chance_pair _ _ _)
  intro z hz
  by_cases hv : ∃ x, predicted w (Y x) z ≤ δ
  · exact .inl hv
  right
  push Not at hv
  have hh' : c ≤ residual w t (survey z) + chance (survey z) (hostile p Y) :=
    hc' (survey z) (fun x => (hv x).le)
  linarith [(hostile_small hη.le hz).trans hN.le]

end
end ModuleSAT

