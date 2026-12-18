module
public import Sockets.Compression

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} {n k m d N j l : ℕ} {a b C c t δ ε : ℝ}
  {tag : Fin k → Y} {i u : Fin k} {r z : Fin n} {D E : Fin k → Rate Q}
variable [Fintype S] {M : Model S Q k} {A A' : Sheet Q k n} {e σ τ : Design n tag}
  {K L : Rate (Config S n)} {p : Dist S} {q : Dist (Config S n)}
variable {I : Type} [Fintype I] [DecidableEq I] {ρ : Trial (Config S n)}
  {J : Type} [Fintype J] [DecidableEq J] {T : I → Dist (Wire n k)}
variable [DecidableEq Y] {hA : (free A).Nonempty} {s : I → Wire n k}

variable [Fintype Q] [Nonempty S] {h η : ℝ} {μ ν : Fin k → Trial Q} {w : I → Wire n k}
  {G : Rate (S × (I → Q))} {f : (Fin k → Trial Q) → Dist (I → Q) → ℝ}
  {U : (Fin k → Trial Q) → Dist S → ℝ}

omit [DecidableEq Y] in
theorem panel_continuous (hf : Continuous (Function.uncurry f)) (he : 0 < ε) :
    ∃ C a, 0 ≤ C ∧ 0 ≤ a ∧ PanelTest f C ε a := by
  let Z := (Fin k → Trial Q) × Dist (I → Q) × Dist (I → Q)
  let F (z : Z) := |f z.1 z.2.1 - f z.1 z.2.2| - ε
  let d (z : Z) := diff z.2.1 z.2.2
  have hc : Continuous F :=
    ((hf.comp (continuous_fst.prodMk continuous_snd.fst)).sub
      (hf.comp (continuous_fst.prodMk continuous_snd.snd))).abs.sub continuous_const
  have hd : Continuous d := diff_ct.comp continuous_snd
  have hm : ∃ a : ℝ, 0 ≤ a ∧ ∀ z, F z ≤ a*d z := by
    refine compact_modulus id d hc fun z hz => ⟨_,hd,fun _ => diff_nn _ _,?_,1,zero_le_one,
      fun _ => by simp⟩
    refine delta_pos ?_
    intro h
    simp [F,h,he.not_ge] at hz
  obtain ⟨a,ha,hh⟩ := hm
  obtain ⟨C,hC,hu⟩ := ct_bounded hf
  exact ⟨C,a,hC,ha,hf,fun μ p => hu (μ,p),fun μ p q => sub_le_iff_le_add'.mp (hh (μ,p,q))⟩

def Fits (M : Model S Q k) (tag : Fin k → Y) (n : ℕ) [NeZero n] (N : ℕ)
    (b δ ε : ℝ) (f : (Fin k → Trial Q) → Dist (I → Q) → ℝ) :=
  ∀ A : Sheet Q k n, Legal A b → δ*n ≤ (free A).card →
    ∀ (hA : (free A).Nonempty) (s : I → Wire n k),
      Function.Injective s → (∀ i, (s i).1 ∈ free A) →
      |panel M tag hA N s f - sampled M tag hA N (Prod.snd ∘ s) f| ≤ ε

theorem Ready.fits (l : Ready M tag b) (hδ : 0 < δ) (hh : 0 < h) (he : 0 < ε)
    (hf : Continuous (Function.uncurry f)) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (N : ℕ) [NeZero N], h*n ≤ (N:ℝ) →
      Fits M tag n N b δ ε f := by
  obtain ⟨C,a,hC,ha,hf'⟩ := panel_continuous hf (show 0 < ε/3 by positivity)
  filter_upwards [l.panel_approx hδ hh he hC ha I] with n hn _ N _ hN A v hz hA s hi hd
  exact hn N hN A v hz hA s hi hd f hf'

def rootPay (p : Dist S) (G : Rate (S × (I → Q))) (_μ : Fin k → Trial Q) (q : Dist (I → Q)) :=
  gain G (p.prod q)

def rootLook (p : Dist S) (G : Rate (S × (I → Q)))
    (U : (Fin k → Trial Q) → Dist S → ℝ) (μ : Fin k → Trial Q) (q : Dist (I → Q)) :=
  av (out (p.prod q) G) fun u => U μ (u.image Prod.fst)

omit [DecidableEq Y] [Nonempty S] in
theorem rootPay_ct (p : Dist S) (g : Block G a) (k : ℕ) :
    Continuous (Function.uncurry (rootPay (k := k) p G)) :=
  g.gain_ct.comp (Dist.prod_ct continuous_const continuous_snd)

omit [DecidableEq Y] [Nonempty S] in
theorem rootLook_ct (p : Dist S) (g : Block G a) (hu : Continuous (Function.uncurry U)) :
    Continuous (Function.uncurry (rootLook p G U)) :=
  av_vary (ν := fun z : (Fin k → Trial Q) × Dist (I → Q) => out (p.prod z.2) G)
    (f := fun (z : (Fin k → Trial Q) × Dist (I → Q)) (q : Dist (S × (I → Q))) => U z.1 (q.image Prod.fst))
    (g.out_ct.comp (Dist.prod_ct continuous_const continuous_snd))
    (hu.comp (continuous_fst.fst.prodMk ((Dist.image_ct (Prod.fst : S × (I → Q) → S)).comp continuous_snd)))

def insertMap (M : Model S Q k) (w : I → Wire n k) (z : Config S (n+1)) :=
  (fresh z, select M w (old z))

omit [DecidableEq Y] [Nonempty S] in
theorem insert_dist (p : Dist S) (M : Model S Q k) (w : I → Wire n k) (q : Dist (Config S n)) :
    (adjoin p q).image (insertMap M w) = p.prod (collect M q w) := by
  apply Dist.ext_E
  intro f
  simp only [Dist.image_E,adjoin_E,insertMap,fresh_cons,old_cons,Dist.prod_E,collect]

omit [DecidableEq Y] [Nonempty S] in
theorem insert_gain (p : Dist S) (M : Model S Q k) (w : I → Wire n k)
    (G : Rate (S × (I → Q))) (μ : Fin k → Trial Q) (q : Dist (Config S n)) :
    gain (pull G (insertMap M w)) (adjoin p q) = rootPay p G μ (collect M q w) := by
  rw [gain_pull,insert_dist];rfl

omit [DecidableEq Y] [Nonempty S] in
theorem insert_out (p : Dist S) (M : Model S Q k) (w : I → Wire n k)
    (g : Block G a) (μ : Fin k → Trial Q) (q : Dist (Config S n))
    (hu : Continuous (Function.uncurry U)) :
    av (out (adjoin p q) (pull G (insertMap M w))) (fun u => U μ (u.image fresh)) =
      rootLook p G U μ (collect M q w) := by
  have he (u : Dist (Config S (n+1))) :
      u.image fresh = (u.image (insertMap M w)).image Prod.fst :=
    (u.image_comp (insertMap M w) Prod.fst).symm
  have hc : Continuous fun u : Dist (S × (I → Q)) => U μ (u.image Prod.fst) :=
    hu.comp (continuous_const.prodMk (Dist.image_ct _))
  simp only [he]
  rw [g.pull_out _ _ hc,insert_dist]
  rfl

end
end Sockets

