module
public import Bethe.Domination

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T : Tree} {c W L s t : ℝ} {d k r n : ℕ} {x y : T.V → ℝ}

variable {D : ℕ → ℕ} {X : ℕ → T.V → ℝ}


variable {S : Tree}

theorem Bounded.up (hW : T.Bounded W) (h : W ≤ L) : T.Bounded L :=
  ⟨hW.1.trans h,fun v => (hW.2.1 v).trans h,fun v i => (hW.2.2 v i).trans h⟩

def Rule.limit (F : ℕ → Rule c) (T : Tree) := upper (T:=T) (fun n => (F n).run T)

theorem Rule.trial_limit (F : ℕ → Rule c) (T : Tree) : T.Trial c (Rule.limit F T) :=
  upper_trial (fun n => (F n).trial T)

/-- A single sequence of local functions works simultaneously for all
unimodular lifts with the specified unmarked (b,w) law. -/
theorem recover_rules (hc : 0 < c) (hW : T.Bounded W) (hs : T.Schedule c D) :
    ∃ F : ℕ → Rule c, ∀ S : Tree, T.Same S → ∀ {L : ℝ}, S.Bounded L →
      S.Recovery c D (fun n => (F n).run S) := by
  choose A hA using fun n => Rule.approx hc (tilted_bounded hW n (D n)) (T.tilted_cap n (D n))
    (sq_pos_of_pos (bias_pos n))
  let F (n : ℕ) := ((A n).onCut (D n)).shift (bias_pos n).le
  refine ⟨F,?_⟩
  intro S he L hL
  have ht := hW.up (le_max_left W L)
  have hu := hL.up (le_max_right W L)
  refine ⟨hs.same hc ht hu he,fun n => (F n).trial S,fun n => ?_⟩
  have hh : (T.tilted n (D n)).Same (S.tilted n (D n)) := (he.field (bias_pos n).le).cut (D n)
  have hi := tilted_bounded ht n (D n)
  have hj := tilted_bounded hu n (D n)
  have h1 := T.tilted_cap n (D n)
  have h2 := S.tilted_cap n (D n)
  have h := hA n
  rw [hh.best hc hi hj h1 h2,(A n).same_value hc hi hj h1 h2 hh] at h
  exact (sub_le_iff_le_add.mp h.le)

theorem deterministic (hc : 0 < c) (hW : T.Bounded W) :
    ∃ F : ℕ → Rule c, ∀ S : Tree, T.Same S → ∀ {L : ℝ}, S.Bounded L →
      S.Greatest c (Rule.limit F S) ∧
      ∀ᵐ v ∂S.μ, Tendsto (fun n => (F n).run S v) atTop (𝓝 (Rule.limit F S v)) := by
  obtain ⟨D,hD⟩ := schedule_exists hc hW
  obtain ⟨F,hF⟩ := recover_rules hc hW hD
  exact ⟨F,fun S h _ hL => ⟨(hF S h hL).greatest hc hL,(hF S h hL).converges hc hL⟩⟩

theorem greatest_exists (hc : 0 < c) (hW : T.Bounded W) : ∃ x, T.Greatest c x := by
  obtain ⟨F,hF⟩ := deterministic hc hW
  exact ⟨_,(hF T (.refl T) hW).1⟩

theorem optimum_best (hc : 0 < c) (hW : T.Bounded W) (hf : T.FiniteMean) :
    T.optimum c = T.best c := by
  obtain ⟨x,hx⟩ := greatest_exists hc hW
  refine le_antisymm ((hx.1.value hc hW hf).symm.trans_le (hx.1.1.le hc hW hf)) (best_le hc ?_)
  intro y hy
  exact ((hy.achieves_iff hc hW hf).mpr le_rfl).le hy hc hW

theorem Wins.best (h : T.Wins c x) (hc : 0 < c) (hW : T.Bounded W) (hf : T.FiniteMean) :
    T.value c x = T.best c := (h.value hc hW hf).trans (optimum_best hc hW hf)

/-- The supremum over all joint unimodular decorations. Using real
lower levels handles a possibly divergent negative edge contribution. -/
def levels (T : Tree) (c : ℝ) : Set ℝ :=
  {s | ∃ (S : Tree) (L : ℝ) (x : S.V → ℝ), T.Same S ∧ S.Bounded L ∧ S.Trial c x ∧ S.Achieves c x s}

def bethe (T : Tree) (c : ℝ) := sSup (T.levels c)

theorem optimum_max (hc : 0 < c) (hW : T.Bounded W) : IsGreatest (T.levels c) (T.optimum c) := by
  obtain ⟨x,hx⟩ := greatest_exists hc hW
  refine ⟨⟨T,W,x,.refl T,hW,hx.1⟩,?_⟩
  rintro s ⟨S,L,x,h,hL,hx,hs⟩
  rw [h.optimum hc (hW.up (le_max_left W L)) (hL.up (le_max_right W L))]
  exact hs.le hx hc hL

theorem bethe_eq (hc : 0 < c) (hW : T.Bounded W) : T.bethe c = T.optimum c :=
  (optimum_max hc hW).csSup_eq

theorem Same.bethe (h : T.Same S) (c : ℝ) : T.bethe c = S.bethe c := by
  have hr : T.levels c = S.levels c := by
    ext s
    exact ⟨fun ⟨R,L,x,h',ha⟩ => ⟨R,L,x,h.symm.trans h',ha⟩,
      fun ⟨R,L,x,h',ha⟩ => ⟨R,L,x,h.trans h',ha⟩⟩
  rw [Tree.bethe,Tree.bethe,hr]

theorem bethe_attained (hc : 0 < c) (hW : T.Bounded W) :
    ∃ F : ℕ → Rule c, ∀ S : Tree, T.Same S → ∀ {L : ℝ}, S.Bounded L →
      S.Trial c (Rule.limit F S) ∧ S.Achieves c (Rule.limit F S) (T.bethe c) ∧
      ∀ᵐ v ∂S.μ, Tendsto (fun n => (F n).run S v) atTop (𝓝 (Rule.limit F S v)) := by
  obtain ⟨F,hF⟩ := deterministic hc hW
  refine ⟨F,fun S he _ hL => ?_⟩
  rw [he.bethe,bethe_eq hc hL]
  exact ⟨(hF S he hL).1.1.1,(hF S he hL).1.1.2,(hF S he hL).2⟩

end
end Bethe.Tree
