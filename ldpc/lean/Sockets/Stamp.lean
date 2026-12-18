module
public import Sockets.Remap

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Y : Type} {n k : ℕ} {tag : Fin k → Y} {i j : Fin k}
  {e v : Design (n+1) tag} {x y : Wire n k} {a b C δ : ℝ} {w : Fin k → Wire (n+1) k}
  {f : Design (n+1) tag → ℝ}

variable {V : Finset (Fin (n+1))} {ρ : Pattern k}

def stamp (V : Finset (Fin n)) (x : Wire n k) :=
  if x.1 ∈ V then some x.2 else none

def separated (V : Finset (Fin n)) (s : Fin k → Wire n k) :=
  ∀ i j, (s i).1 ∈ V → (s j).1 ∈ V → (s i).1 = (s j).1 → i = j

theorem stamp_eq {x y : Wire n k} {R : Finset (Fin n)}
    (h : stamp R x = stamp R y) :
    (x.1 ∈ R ↔ y.1 ∈ R) ∧ (x.1 ∈ R → x.2 = y.2) := by
  unfold stamp at h
  split_ifs at h with hx hy hy <;> simp_all

theorem stamp_remap (hi : separated V (origins v))
    (hj : Function.Injective (Prod.fst ∘ origins e))
    (he : stamp V ∘ origins v = stamp V ∘ origins e) :
    ∃ σ : Design (n+1) tag, Remap V σ ∧ origins v = origins (e*σ) := by
  let s := origins v
  let w := origins e
  have hh (i) : ((s i).1 ∈ V ↔ (w i).1 ∈ V) ∧ ((s i).1 ∈ V → (s i).2 = (w i).2) :=
    stamp_eq (congrFun he _)
  let A := {i : Fin k // (s i).1 ∈ V}
  let D := {i : Fin k // (s i).1 ∉ V}
  have hs : Function.Injective (fun i : A => (s i.val).1) := fun i j h =>
    Subtype.ext (hi _ _ i.property j.property h)
  have hw : Function.Injective (fun i : A => (w i.val).1) := fun i j h => Subtype.ext (hj h)
  obtain ⟨g,hg,hg',_⟩ := placement (t := fun _ => ()) (P := fun r => r ∈ V)
    hs hw (fun _ => rfl) (fun i => i.property) (fun i => (hh _).1.mp i.property)
  have hs' : Function.Injective (fun i : D => s i.val) := fun i j h =>
    Subtype.ext (origins_inj v h)
  have hw' : Function.Injective (fun i : D => w i.val) := fun i j h =>
    Subtype.ext (origins_inj e h)
  obtain ⟨τ,hτ,hτ',_⟩ := placement (t := kind (n+1) tag) (P := fun x => x.1 ∉ V)
    hs' hw' (fun i => (origins_tag v i.val).trans (origins_tag e i.val).symm)
    (fun i => i.property) (fun i => mt (hh _).1.mpr i.property)
  have hz (r) : g.val r ∈ V ↔ r ∈ V := by
    constructor
    · exact fun hr => by_contra fun hn => hn ((hg' _ hn) ▸ hr)
    intro hr
    by_contra hn
    exact hn ((g.val.injective (hg' _ hn)).symm ▸ hr)
  let σ := rowMap tag g.val * τ
  have hm : Remap V σ :=
    ⟨g.val,hz,fun r hr j => by
      unfold σ
      rw [deck_mul,hτ' (r,j) (not_not.mpr hr),rowMap_apply]⟩
  have hσ (i) : σ.val (s i) = w i := by
    change (rowMap tag g.val * τ).val (s i) = _
    rw [deck_mul]
    by_cases h : (s i).1 ∈ V
    · rw [hτ' (s i) (not_not.mpr h),rowMap_apply]
      exact Prod.ext (hg ⟨i,h⟩) ((hh _).2 h)
    rw [hτ ⟨i,h⟩,rowMap_apply,hg' _ (mt (hh i).1.mpr h)]
  refine ⟨σ,hm,funext fun i => ?_⟩
  exact ((origins_at _ i).mpr (by rw [deck_mul,hσ];exact deck_inv' e _)).symm

theorem orbit_stamp (f : Design (n+1) tag → ℝ)
    (hf : ∀ σ, Remap V σ → ∀ e, f (e*σ) = f e)
    (hi : separated V (origins v))
    (hj : Function.Injective (Prod.fst ∘ origins e))
    (he : stamp V ∘ origins v = stamp V ∘ origins e) :
    orbitAvg f e = orbitAvg f v := by
  obtain ⟨σ,hσ,h⟩ := stamp_remap hi hj he
  rw [orbitAvg_eq f h,orbitAvg,orbitAvg]
  exact (wireLaw n tag).eq fun g => by rw [← mul_assoc,hf σ hσ]

end
end Sockets

