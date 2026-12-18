module
public import Sockets.Stamp

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Y : Type} {n k : ℕ} {tag : Fin k → Y} {i j : Fin k}
  {e v : Design (n+1) tag} {x y : Wire n k} {a b C δ : ℝ} {w : Fin k → Wire (n+1) k}
  {f : Design (n+1) tag → ℝ}

variable {V : Finset (Fin (n+1))} {ρ : Pattern k}

def Routed (tag : Fin k → Y) (ρ : Pattern k) :=
  ∀ i j, ρ i = some j → tag j = tag i

theorem stamp_routed (V : Finset (Fin (n+1))) (h : ∀ i, tag (w i).2 = tag i) :
    Routed tag (stamp V ∘ w) := by
  intro i j he
  simp only [Function.comp_apply,stamp] at he
  split at he
  · exact (Option.some.inj he) ▸ h i
  contradiction

variable [DecidableEq Y]

def chance (tag : Fin k → Y) (V : Finset (Fin n)) [NeZero n] (i : Fin k) :=
  (randomSlot n tag i).image (stamp V)

theorem chance_law (tag : Fin k → Y) (V : Finset (Fin n)) [NeZero n] :
    Choice (chance tag V) (routes tag) ((V.card:ℝ)/n) := by
  constructor
  intro i f
  rw [chance,Dist.image_E,randomSlot_E]
  let a := (routes tag i).E fun j => f (some j)
  have he (r : Fin n) : (routes tag i).E (fun j => f (stamp V (r,j))) =
      f none + if r ∈ V then a - f none else 0 := by
    by_cases hr : r ∈ V <;> simp [stamp,hr,a,Dist.const]
  simp only [he,Dist.add,Dist.const]
  have hn := cast_pos n
  simp only [uni,Dist.uniform_E,Fintype.card_fin,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,nsmul_eq_mul,a]
  field_simp
  ring

theorem chance_supported (h : joint (chance tag V) ρ ≠ 0) : Routed tag ρ := by
  intro i j he
  by_contra ht
  have hh := joint_supported h i
  rw [chance,he] at hh
  apply hh
  simp only [Dist.image,Dist.E]
  refine sum_eq_zero fun x _ => ?_
  by_cases hx : randomSlot (n+1) tag i x = 0
  · simp [hx]
  have hu : stamp V x ≠ some j := by
    unfold stamp
    split
    · exact fun hz => ht ((Option.some.inj hz) ▸ randomSlot_tag hx)
    simp
  simp [hu]

def Chart (V : Finset (Fin (n+1))) (f : Design (n+1) tag → ℝ)
    (g : Pattern k → ℝ) :=
  ∀ ρ, Routed tag ρ → ∃ v, separated V (origins v) ∧ stamp V ∘ origins v = ρ ∧
    orbitAvg f v = g ρ

theorem Chart.bound {g : Pattern k → ℝ} (h : Chart V f g)
    (hr : ∀ σ, Remap V σ → ∀ e, f (e*σ) = f e)
    (hc : 0 ≤ C) (hf : SwapBound f C) :
    |(wireLaw (n+1) tag).E f - (joint (chance tag V)).E g| ≤
      (3*(k:ℝ)^3*C) / ((n:ℝ)+1) := by
  have he := joint_transform_E (randomSlot (n+1) tag) (fun _ => stamp V) g
  rw [show (joint (chance tag V)).E g = _ from he.symm]
  refine exchange_bound hc hf (fun w => g (stamp V ∘ w)) ?_ ?_
  · intro w hw
    obtain ⟨v,_,_,hv⟩ := h _ (stamp_routed V hw)
    exact ⟨v,hv.symm⟩
  intro w hw hi e he
  obtain ⟨v,hv,hs,hg⟩ := h _ (stamp_routed V hw)
  subst w
  exact (orbit_stamp f hr hv hi hs).trans hg

end
end Sockets

