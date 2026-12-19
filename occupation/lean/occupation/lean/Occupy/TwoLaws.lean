module
public import Occupy.Generating
public import Occupy.WiringMoment

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}
variable {A : Batch r s d}
variable {x₁ x₂ : Fin A.n → Bool} {v₁ v₂ : Mask A.m (r+s)} {e : Wire A}

def singleColor (P : Params r s d) (A : Batch r s d) :
    Paint A.n d A.m (r+s) (fun _ : Unit => r+s) where
  vertex := fun _ => ()
  factor := fun _ _ => ()
  var_count := fun c => by simp [pop,A.balance]
  fac_count := fun i c => by simp [pop]
  hd := P.hd
  hm := A.hm
  hw := fun _ => Nat.add_pos_left P.hr _

def colorSizes (r s : ℕ) (c : Bool) := if c then r else s

def plantedColor (P : Params r s d) (hx : x₁ ∈ bits (Fin A.n) A.a) (hv : v₁ ∈ masks r s A.m) :
    Paint A.n d A.m (r+s) (colorSizes r s) where
  vertex := x₁
  factor := v₁
  var_count := by
    rintro (_|_)
    · rw [pop_false (in_bits.mp hx) (Fintype.card_fin A.n), A.zero]; rfl
    · rw [in_bits.mp hx,A.one]; rfl
  fac_count := by
    rintro i (_|_)
    · exact pop_false (in_masks.mp hv i) (Fintype.card_fin _)
    · exact in_masks.mp hv i
  hd := P.hd
  hm := A.hm
  hw := by rintro (_|_); exact P.hs; exact P.hr

theorem single_all (P : Params r s d) (A : Batch r s d) :
    box (singleColor P A).f (singleColor P A).g = univ := by
  ext e
  exact iff_of_true (in_box.mpr fun _ => rfl) (mem_univ _)

theorem ordinary_generating (P : Params r s d) (L : ℕ) (u : ℕ → ℝ) :
    Tendsto (fun A => av (univ : Finset (Wire A)) (generating L u))
      (large r s d) (𝓝 (exp (activity d (r+s) 1 L u))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := generating_uniform (Nat.add_pos_left P.hr s) (fun _ : Unit => r+s) d L u hε
  filter_upwards [(many _ _ _).eventually he] with X h
  have hg := h X.n (singleColor P X)
  rw [Real.dist_eq]
  rwa [single_all] at hg

theorem planted_generating (P : Params r s d) (L : ℕ) (u : ℕ → ℝ) :
    Tendsto (fun A => av univ (fun e => Y A e * generating L u e))
      (large r s d) (𝓝 (exp (activity d (r+s) 2 L u))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := generating_uniform (Nat.add_pos_left P.hr s) (colorSizes r s) d L u (half_pos hε)
  filter_upwards [(many _ _ _).eventually he] with X h
  rw [Real.dist_eq,bias P X]
  refine lt_of_le_of_lt (av_control (bits_ne X) ?_) (half_lt_self hε)
  intro x hx
  refine av_control (masks_ne _ _ _) ?_
  intro v hv
  exact (h X.n (plantedColor P hx hv)).le
end
end Occupy
