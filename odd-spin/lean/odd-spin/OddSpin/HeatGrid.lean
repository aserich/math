module

public import OddSpin.Cuts

@[expose] public section
open MeasureTheory Real Filter Topology Set
namespace OddSpin.Heat
noncomputable section

/-! # Piecewise backward profiles -/

def Piece (B : ℝ → ℝ) (U : ℝ → Leaf) (a b : ℝ) :=
  ∃ m, Flat B a b m ∧ ∀ t ∈ Icc a b, U t = (U b).path m b t

def Run (B : ℝ → ℝ) (U : ℝ → Leaf) (a b : ℝ) :=
  ∃ S : Set ℝ, S.Finite ∧
    ∀ s t, a ≤ s → s < t → t ≤ b → Disjoint (Ioo s t) S → Piece B U s t

variable {B C D : ℝ → ℝ} {U V Z : ℝ → Leaf} {a b c s t : ℝ} {m : Coeff}

lemma Run.nil (B : ℝ → ℝ) (U : ℝ → Leaf) (a : ℝ) : Run B U a a :=
  ⟨∅,finite_empty,fun _ _ h₁ h₂ h₃ => False.elim (by linarith)⟩

lemma Run.restrict (h : Run B U a b) (hs : a ≤ s) (ht : t ≤ b) : Run B U s t := by
  obtain ⟨S,h,h'⟩ := h
  exact ⟨S,h,fun _ _ h₁ h₂ h₃ => h' _ _ (hs.trans h₁) h₂ (h₃.trans ht)⟩

lemma Piece.sub (hp : Piece B U a b) (hs : a ≤ s) (ht : t ≤ b) (hst : s ≤ t) :
    Piece B U s t := by
  obtain ⟨m,f,h⟩ := hp
  refine ⟨m,fun _ hz => f _ (Ioo_subset_Ioo hs ht hz),fun z hz => ?_⟩
  rw [h z ⟨hs.trans hz.1,hz.2.trans ht⟩,h t ⟨hs.trans hst,ht⟩]
  unfold Leaf.path
  rw [Leaf.add_step _ _ (sub_nonneg.mpr ht) (sub_nonneg.mpr hz.2),show t-z+(b-t)=b-z by ring]

lemma Piece.run (hp : Piece B U a b) : Run B U a b :=
  ⟨∅,finite_empty,fun _ _ h₁ h₂ h₃ _ => hp.sub h₁ h₃ h₂.le⟩

lemma Piece.congr (hp : Piece B U a b) (hab : a ≤ b)
    (he : ∀ t ∈ Icc a b, V t = U t) : Piece B V a b := by
  obtain ⟨m,f,h⟩ := hp
  exact ⟨m,f,fun t ht => by rw [he t ht,he b ⟨hab,le_rfl⟩,h t ht]⟩

lemma Run.join (h : Run B U a t) (k : Run B V t b) (he : U t = V t) :
    Run B (fun x => if x < t then U x else V x) a b := by
  obtain ⟨S,hs,h⟩ := h
  obtain ⟨T,ht,k⟩ := k
  refine ⟨insert t (S∪T),(hs.union ht).insert _,fun u v h₁ h₂ h₃ hd => ?_⟩
  obtain ⟨hn,hd⟩ := disjoint_insert_right.mp hd
  rcases le_or_gt v t with hv|hv
  · apply (h u v h₁ h₂ hv (hd.mono_right subset_union_left)).congr h₂.le
    intro x hx
    rcases (hx.2.trans hv).eq_or_lt with rfl|hx'
    · simp [he]
    simp [hx']
  have hu : t ≤ u := le_of_not_gt (fun h' => hn ⟨h',hv⟩)
  apply (k u v hu h₂ h₃ (hd.mono_right subset_union_right)).congr h₂.le
  exact fun _ hx => ite_eq_right (not_lt.mpr (hu.trans hx.1))

lemma Run.of_flat (m : Coeff) (l : Leaf) (f : Flat B a b m) :
    Run B (l.path m b) a b :=
  Piece.run ⟨m,f,by simp⟩

lemma Stair.solve (h : Stair B) (hab : a ≤ b) (l : Leaf) :
    ∃ U, Run B U a b ∧ U b = l := by
  obtain ⟨S,hS,h⟩ := h.pieces
  suffices ∀ l, ∃ U, Run B U a b ∧ U b = l from this l
  apply Heat.pieces hab (fun r u => ∀ l, ∃ U, Run B U r u ∧ U u = l) hS
  · exact fun r _ l => ⟨fun _ => l,Run.nil _ _ _,rfl⟩
  · intro r t u _ _ htu _ h₁ h₂ l
    obtain ⟨V,hv,hv'⟩ := h₂ l
    obtain ⟨U,hu,hu'⟩ := h₁ (V t)
    exact ⟨_,hu.join hv hu',by rw [ite_eq_right (not_lt.mpr htu.le),hv']⟩
  intro r u _ hru _ hd l
  obtain ⟨m,f⟩ := h r u hru hd
  exact ⟨_,Run.of_flat m l f,l.path_end m u⟩

lemma Run.parts (h : Run B U a b) (k : Run C V a b) (hab : a ≤ b)
    (P : ℝ → ℝ → Prop) (he : ∀ r ∈ Icc a b, P r r)
    (hj : ∀ r t u, a ≤ r → r < t → t < u → u ≤ b → P r t → P t u → P r u)
    (hp : ∀ r u, a ≤ r → r < u → u ≤ b → Piece B U r u → Piece C V r u → P r u) :
    P a b := by
  obtain ⟨S,hS,h⟩ := h
  obtain ⟨T,hT,k⟩ := k
  exact pieces hab _ (hS.union hT) he hj fun r u ar ru ub hd => hp _ _ ar ru ub
    (h r u ar ru ub (hd.mono_right subset_union_left))
    (k r u ar ru ub (hd.mono_right subset_union_right))

lemma Run.triple (h : Run B U a b) (k : Run C V a b) (l : Run D Z a b) (hab : a ≤ b)
    (P : ℝ → ℝ → Prop) (he : ∀ r ∈ Icc a b, P r r)
    (hj : ∀ r t u, a ≤ r → r < t → t < u → u ≤ b → P r t → P t u → P r u)
    (hp : ∀ r u, a ≤ r → r < u → u ≤ b →
      Piece B U r u → Piece C V r u → Piece D Z r u → P r u) : P a b := by
  obtain ⟨S,hS,h⟩ := h
  obtain ⟨T,hT,k⟩ := k
  obtain ⟨E,hE,l⟩ := l
  exact pieces hab _ ((hS.union hT).union hE) he hj fun r u ar ru ub hd => hp _ _ ar ru ub
    (h r u ar ru ub ((hd.mono_right subset_union_left).mono_right subset_union_left))
    (k r u ar ru ub ((hd.mono_right subset_union_left).mono_right subset_union_right))
    (l r u ar ru ub (hd.mono_right subset_union_right))

def solution (c : ℝ) (B : ℝ → ℝ) : ℝ → Leaf := by
  classical
  exact if h : Stair B ∧ 0 ≤ c then (h.1.solve h.2 terminal).choose else fun _ => terminal

lemma solved (h : Stair B) (hc : 0 ≤ c) :
    Run B (solution c B) 0 c ∧ solution c B c = terminal := by
  unfold solution
  rw [dite_eq_left (show Stair B ∧ 0 ≤ c from ⟨h,hc⟩)]
  exact (h.solve hc terminal).choose_spec

def stepSite (c : ℝ) (B : ℝ → ℝ) := (solution c B 0).F 0

end
end OddSpin.Heat
