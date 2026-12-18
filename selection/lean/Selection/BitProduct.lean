module
public import Selection.HeldSlot
public import Selection.Entropy

/-! Independent binary observations.  All expectation identities are finite sums. -/
@[expose] public section
open Selection Real Finset
noncomputable section
namespace Sparse.SBM
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I]

def mix (p : Selection.Dist X) (K : X → Selection.Dist Y) : Selection.Dist Y :=
  ⟨fun y => p.E fun x => K x y,fun _ => p.nonneg fun _ => Dist.nn _ _,by
    rw [← p.sum univ (fun x y => K x y)]
    simp⟩

theorem mix_E (p : Selection.Dist X) (K : X → Selection.Dist Y) (f : Y → ℝ) :
    (mix p K).E f = p.E fun x => (K x).E f := by
  change (∑ y, (p.E fun x => K x y) * f y) = p.E fun x => ∑ y, K x y * f y
  rw [p.sum univ (fun x y => K x y * f y)]
  simp only [p.right]

theorem mix_pos (p : Selection.Dist X) {K : X → Selection.Dist Y}
    (h : ∀ x y, 0 < K x y) (y : Y) : 0 < mix p K y := by
  obtain ⟨i, hi⟩ : ∃ i, 0 < p i := by
    by_contra! h'
    have h0 := sum_nonpos (s := univ) (fun i _ => h' i)
    rw [p.one] at h0
    exact one_pos.not_ge h0
  exact sum_pos' (fun x _ => mul_nonneg (p.nn x) (h x y).le)
    ⟨i,mem_univ _,mul_pos hi (h i y)⟩

def post (p : Selection.Dist X) (K : X → Selection.Dist Y) (y : Y) :=
  tilted p (fun x => K x y)

theorem bayes (p : Selection.Dist X) (K : X → Selection.Dist Y) (f : X → Y → ℝ) :
    (mix p K).E (fun y => (post p K y).E (fun x => f x y)) =
    p.E fun x => (K x).E (f x) := by
  change (∑ y, (p.E fun x => K x y) * (post p K y).E (fun x => f x y)) = p.E fun x => ∑ y, K x y * f x y
  rw [p.sum univ (fun x y => K x y * f x y)]
  exact sum_congr rfl fun y _ => tilted_E p (v := fun x => K x y) (fun x => (K x).nn y) (fun x => f x y)

/-- This convention makes every finite-size law a probability, even before
the first size at which all of the prescribed probabilities are legal. -/
def coin (t : ℝ) : Selection.Dist Bool :=
  if h : t ∈ Set.Icc (0:ℝ) 1 then
    ⟨fun b => if b then t else 1-t,fun b => by
      cases b
      · exact sub_nonneg.mpr h.2
      · exact h.1,by simp ⟩
  else atom false

theorem coin_apply {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (b : Bool) :
    coin t b = if b then t else 1-t := by rw [coin,dite_eq_left ht]; rfl

theorem coin_pos {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) (b : Bool) : 0 < coin t b := by
  rw [coin_apply (Set.Ioo_subset_Icc_self ht)]
  split
  · exact ht.1
  · exact sub_pos.mpr ht.2

def bits (w : I → ℝ) := joint (fun i => coin (w i))

theorem bits_pos {w : I → ℝ} (hw : ∀ i, w i ∈ Set.Ioo (0:ℝ) 1)
    (y : I → Bool) : 0 < bits w y :=
  prod_pos fun i _ => coin_pos (hw i) (y i)

theorem resample {A : Type} [Fintype A] (u : I → Selection.Dist A) (i : I)
    (q : Selection.Dist A) (f : (I → A) → ℝ) :
    (joint (Function.update u i q)).E f =
      (joint u).E (fun y => q.E fun b => f (Function.update y i b)) := by
  have hold (c : A) : (joint u).image (fun z => Function.update z i c) =
      joint (Function.update u i (atom c)) := by
    let v := fun j : I => fun x : A => if j = i then c else x
    have he (z : I → A) : Function.update z i c = fun j => v j (z j) := by
      funext j
      by_cases h : j = i <;> simp [h,v]
    rw [funext he,joint_transform]
    apply congrArg joint
    funext j
    by_cases h : j = i
    · subst j
      rw [Function.update_self]
      apply Dist.ext_E
      intro g
      simp [Dist.image_E,Dist.atom_E,v]
    rw [Function.update_of_ne h]
    simpa only [v,h,ite_false] using! (u j).image_id
  rw [Dist.swap]
  have hev (c : A) : (joint u).E (fun y => f (Function.update y i c)) =
      (joint (Function.update u i (atom c))).E f := by
    rw [← hold,Dist.image_E]
  simp only [hev]
  rw [← mix_E q (fun c => joint (Function.update u i (atom c))) f]
  exact congrArg (fun r : Selection.Dist (I → A) => r.E f) (Selection.Dist.ext (fun y => (joint_mix u i q y).symm))

theorem condition {A : Type} [Fintype A] (u : I → Selection.Dist A) (i : I)
    (f : (I → A) → ℝ) :
    (joint u).E f = (joint u).E (fun y => (u i).E fun b => f (Function.update y i b)) := by
  simpa only [Function.update_eq_self] using resample u i (u i) f

theorem marginal {A : Type} [Fintype A] (u : I → Selection.Dist A) (i : I) (f : A → ℝ) :
    (joint u).E (fun y => f (y i)) = (u i).E f := by
  rw [condition u i]
  simp only [Function.update_self,Dist.const]

def smooth (i : I) (t : ℝ) (f : (I → Bool) → ℝ) (y : I → Bool) :=
  (1-t) * f (Function.update y i false) + t * f (Function.update y i true)

theorem replace_bit (w : I → ℝ) (i : I) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (f : (I → Bool) → ℝ) :
    (bits (Function.update w i t)).E f = (bits w).E (smooth i t f) := by
  have h : (fun j => coin (Function.update w i t j)) =
      Function.update (fun j => coin (w j)) i (coin t) := by
    funext j
    by_cases hj : j = i <;> simp [hj]
  unfold bits
  rw [h,resample]
  simp [Dist.E,coin_apply ht,smooth,add_comm]

theorem average_bit (w : I → ℝ) (i : I) (ht : w i ∈ Set.Icc (0:ℝ) 1)
    (f : (I → Bool) → ℝ) :
    (bits w).E f = (bits w).E (smooth i (w i) f) := by
  simpa only [Function.update_eq_self] using replace_bit w i ht f

/-- A function of the bits in s. -/
def Reads (s : Finset I) (f : (I → Bool) → ℝ) :=
  ∀ y z : I → Bool, (∀ i ∈ s, y i = z i) → f y = f z

omit [DecidableEq I] in
theorem reads_all (f : (I → Bool) → ℝ) : Reads univ f :=
  fun _ _ h => congrArg f (funext fun i => h i (mem_univ _))

omit [Fintype I] in
theorem reads_avg {s : Finset I} {i : I} {f : (I → Bool) → ℝ} (h : Reads (insert i s) f)
    (t : ℝ) : Reads s (smooth i t f) := by
  intro y z he
  have h' (b : Bool) : f (Function.update y i b) = f (Function.update z i b) := by
    refine h _ _ ?_
    intro j hj
    by_cases hji : j = i
    · simp [hji]
    rw [Function.update_of_ne hji,Function.update_of_ne hji]
    exact he _ ((mem_insert.mp hj).resolve_left hji)
  rw [smooth,smooth,h',h']

