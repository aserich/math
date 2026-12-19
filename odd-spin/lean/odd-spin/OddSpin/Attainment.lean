module
public import OddSpin.MoveLimit

@[expose] public section
open MeasureTheory Filter Topology Set
namespace OddSpin.Moment
noncomputable section
open Heat Clock

/-! # Compact maxima on prescribed-tree moments

We use the countable product L¹ topology and work with representatives.
Uniqueness in each coordinate is always up to a null set. -/

variable {H : Space} {D : Set (Box H)} {q x z : Box H} {G : Box H → Box H → ℝ}

def distAt (x y : Box H) (i : ℕ) := ∫ t, |x i t-y i t| ∂(axis H i).law
def Approaches (u : ℕ → Box H) (z : Box H) :=
  ∀ i, Tendsto (fun j => distAt (u j) z i) atTop (𝓝 0)
def Precompact (D : Set (Box H)) :=
  ∀ u : ℕ → Box H, (∀ n, u n ∈ D) → ∃ z ∈ D, ∃ φ : ℕ → ℕ,
    StrictMono φ ∧ Approaches (u ∘ φ) z
def Regular (D : Set (Box H)) (g : Box H → ℝ) :=
  ∀ u : ℕ → Box H, (∀ n, u n ∈ D) → ∀ z ∈ D, Approaches u z →
    Tendsto (fun n => g (u n)) atTop (𝓝 (g z))

structure Chosen (D : Set (Box H)) (G : Box H → Box H → ℝ) (x z : Box H) : Prop where
  left : x ∈ D
  right : z ∈ D
  below : ∀ y ∈ D, G x y ≤ G x z
  strict : ∀ y ∈ D, G x z ≤ G x y → Same y z
  best : ∀ v ∈ D, ∃ y ∈ D, G x z ≤ G v y

lemma Approaches.same {u : ℕ → Box H} (ht : Approaches u x) (he : Same x z) :
    Approaches u z := by
  intro i
  refine (ht i).congr' (Eventually.of_forall fun n => ?_)
  apply integral_congr_ae
  filter_upwards [he i] with t h using congrArg (fun w => |u n i t-w|) h

theorem Chosen.stability (hc : Precompact D) (hG : Regular D (G x)) (hs : Chosen D G x z)
    {u : ℝ → Box H} (hu : ∀ t, u t ∈ D)
    (ht : Tendsto (fun h => G x (u h)) (𝓝[>] 0) (𝓝 (G x z))) :
    Tendsto (fun h => diff (pair (u h)) (pair z)) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro v hv
  obtain ⟨y,hy,φ,hφ,h⟩ := hc (u ∘ v) (fun _ => hu _)
  have he : G x y = G x z := tendsto_nhds_unique (hG _ (fun _ => hu _) y hy h)
    ((ht.comp hv).comp hφ.tendsto_atTop)
  exact ⟨φ,(h.same (hs.strict y hy he.ge)) 0⟩

/-- Error under simultaneous transport. Only its *increment* enters
the estimate. In particular no uniform cost error is divided by h. -/
def residue (k : ℕ) (c : ℝ) (G : Box H → Box H → ℝ) (x y : Box H) :=
  G x y - model k c (pair x) (pair y)

structure Acts (D : Set (Box H)) (τ : Warp → Box H → Box H) : Prop where
  closed : ∀ W, ∀ x ∈ D, τ W x ∈ D
  onto : ∀ W, ∀ y ∈ D, ∃ x ∈ D, Same (τ W x) y
  pair : ∀ W, ∀ x ∈ D, Moment.pair (τ W x) = reindex W (Moment.pair x)

def Osc (D : Set (Box H)) (τ : Warp → Box H → Box H)
    (k : ℕ) (c : ℝ) (G : Box H → Box H → ℝ) (r : ℝ) :=
  ∀ W : Warp, ∀ d, W.small d → ∀ x ∈ D, ∀ y ∈ D,
    |residue k c G (τ W x) (τ W y) - residue k c G x y| ≤ r*d

variable {τ : Warp → Box H → Box H} {k : ℕ} {c r : ℝ}

lemma Chosen.translate (h : Chosen D G x z) (hτ : Acts D τ)
    (hg : ∀ v ∈ D, ∀ y w, y ∈ D → w ∈ D → Same y w → G v y = G v w)
    (W : Warp) : ∃ y ∈ D, G x z ≤ G (τ W x) (τ W y) := by
  have hi := hτ.closed W x h.left
  obtain ⟨w,hw,hg'⟩ := h.best _ hi
  obtain ⟨y,hy,he⟩ := hτ.onto W w hw
  exact ⟨y,hy,hg'.trans_eq (hg _ hi _ _ (hτ.closed W y hy) hw he).symm⟩

theorem Chosen.movable (h : Chosen D G x (x^k)) (hc : 0 ≤ c)
    (hp : ∀ y ∈ D, Profile (pair y)) (hτ : Acts D τ)
    (hg : ∀ v ∈ D, ∀ y w, y ∈ D → w ∈ D → Same y w → G v y = G v w)
    (hd : Precompact D) (hr : Regular D (G x))
    (ho : Osc D τ k c G r) :
    CanMove k c (pair x) r := by
  intro E _
  choose u hu hi using (fun a : ℝ => h.translate hτ hg (move E a))
  have hz (a : ℝ) (ha : a ∈ Ioo (0:ℝ) (1/2)) :
      G x (x^k) ≤ G x (u a) +
        (model k c (reindex (move E a) (pair x)) (reindex (move E a) (pair (u a))) -
         model k c (pair x) (pair (u a))) + r*(a*mass E) := by
    have hl := (abs_le.mp (ho _ _ (small E ha) _ h.left _ (hu a))).2
    rw [residue,residue,hτ.pair _ _ h.left,hτ.pair _ _ (hu a)] at hl
    linarith only [hi a,hl]
  have ht : Tendsto (fun a => G x (u a)) (𝓝[>] 0) (𝓝 (G x (x^k))) := by
    have ha : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hf := (ha.mul_const (mass E)).const_mul (c/2+c+c/(k+1)+r)
    rw [zero_mul,mul_zero] at hf
    have hl := hf.const_sub (G x (x^k))
    rw [sub_zero] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_
      (Eventually.of_forall fun a => h.below _ (hu a))
    filter_upwards [shift_small] with a ha'
    have hb := (abs_le.mp (Heat.model_transport E ha' k hc (hp _ h.left) (hp _ (hu a)))).2
    linarith only [hz a ha',hb]
  refine ⟨fun a => pair (u a),h.stability hd hr hu ht,?_⟩
  filter_upwards [shift_small] with a ha
  exact ⟨hp _ (hu a),by linarith only [hz a ha,h.below _ (hu a)]⟩

end
end OddSpin.Moment

