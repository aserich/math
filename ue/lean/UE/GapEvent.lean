module
public import UE.Chance

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
  {k n m l j h D : ℕ} {a b c t r p s ε δ : ℝ}
variable {F G : Board V} {S T : Finset V}
variable {P : UE.Dist V} {R : UE.Dist (Row V k)}
  {x : Table V m k} {y : Config V j}

theorem lead_jump (x : Table V m k) (i : Fin m) (t : Row V k) (b : ℝ) :
    |lead b x - lead b (Function.update x i t)| ≤ 2 := by
  let y := Function.update x i t
  have ha : |hall b x-hall b y| ≤ 1 := peak_change _ inside_gain x i t
  have hb : |hall 1 x-hall 1 y| ≤ 1 := peak_change _ inside_gain x i t
  change |lead b x - lead b y| ≤ _
  rw [abs_le] at ha hb ⊢
  unfold lead
  constructor <;> linarith

theorem lead_small (R : UE.Dist (Row V k)) (h : 0 < t)
    (hu : a+t ≤ (iid R m).E (lead b)) :
    chance (iid R m) (fun x => lead b x < a) ≤ √((m:ℝ)*2^2)/t := by
  refine le_trans (markov _ (f := fun x => |lead b x - (iid R m).E (lead b)|)
    (fun _ => abs_nonneg _) h ?_) (div_le_div_of_nonneg_right
      (iid_l1 R (f := lead b) (fun x i t => lead_jump x i t _)) h.le)
  intro x hx
  exact le_trans (by linarith only [hu,hx]) (neg_le_abs _)

theorem lead_high (h0 : 0 ≤ c) (hk : 0 < k) (hp : p ∈ Set.Ico (0:ℝ) 1)
    (hw : Ceiling k c (reward k c p)) (hb : b < 1) (ha : a < p) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      Fintype.card V = n → chance (iid (iid (uniformLaw V) k) (atRate c n))
        (fun x => lead b x < ((1-b)*a)*n) ≤ ε := by
  obtain ⟨u,hu,hv⟩ := exists_between ha
  have ht := mul_pos (sub_pos.mpr hb) (sub_pos.mpr hu)
  filter_upwards [mean_lead h0 hk hp hw hb hv,(sqrt_ratio (c*2^2)).eventually
    (gt_mem_nhds (mul_pos he ht)),eventually_gt_atTop 0] with n hh hq hn
  intro V _ _ _ hl
  have hs : ((1-b)*a)*n + (1-b)*(u-a)*n ≤ meanLead V k (atRate c n) b :=
    le_trans (by apply le_of_eq;ring) (hh hl)
  refine (lead_small _ (mul_pos ht (Nat.cast_pos.mpr hn)) hs).trans ?_
  rw [div_le_iff₀ (by positivity)]
  have he' := (div_lt_iff₀ (by positivity : 0 < (n:ℝ))).mp hq
  have hl' : (atRate c n:ℝ)*2^2 ≤ c*2^2*n := by
    linarith only [atRate_le h0 n]
  linarith only [he',Real.sqrt_le_sqrt hl']

end
end UE

