import Selection.MulticolorBethe
import Selection.EntropyStatement

/-! Side observations revealing the exact color. At the hard equality table,
the cavity update preserves mixtures of ignorance and perfect information. -/
open Selection Selection.Optimizers Real Finset Filter Topology
noncomputable section
namespace Sparse.Potts
variable {Q : Type} [Fintype Q] [Nonempty Q] [DecidableEq Q] {d s r : ℝ}
local notation "p₀" => Dist.uniform Q
local notation "q₀" => (Fintype.card Q : ℝ)
local notation "W₀" => table Q 2 1

omit [Nonempty Q] in
theorem equality_table (z : Config Q 2) : W₀ z = if z 0 = z 1 then q₀ else 0 := by
  have he : sameColor z ↔ z 0 = z 1 := by
    refine ⟨fun h => h _ _,fun h i j => ?_⟩
    have hu (k : Fin 2) : z k = z 0 := by
      rcases (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) k with rfl|rfl
      · rfl
      exact h.symm
    rw [hu i,hu j]
  by_cases h : z 0 = z 1 <;> simp [table,he,h]

theorem cap (Q : Type) [Fintype Q] [Nonempty Q] : 1 ≤ (Fintype.card Q:ℝ) :=
  by exact_mod_cast Fintype.card_pos (α:=Q)

omit [Nonempty Q] in
theorem table_box (z : Config Q 2) : W₀ z ∈ Set.Icc 0 q₀ := by
  rw [equality_table]; split <;> simp

def erase (Q : Type) [Fintype Q] [Nonempty Q] (r : ℝ) :=
  chord (Dist.uniform Q) (pureLaw (Dist.uniform Q))
    (lawOf (Dist.uniform Q) (draw (Dist.uniform Q) atom)) r

omit [DecidableEq Q] in
theorem erase_eval (hr : r ∈ Set.Icc (0:ℝ) 1) {f : Selection.Dist Q → ℝ} (hf : Continuous f) :
    av (erase Q r) f = (1-r)*f p₀ + r*(p₀).E (fun i => f (atom i)) := by
  rw [erase,chord_eval _ _ _ _ hf,clip01_eq hr,av_pure,mixture_eq _ _ _ hf]

omit [DecidableEq Q] [Nonempty Q] in
theorem color_mean (p : Selection.Dist Q) : Bary p (lawOf p (draw p atom)) := by
  intro j
  rw [mixture_eq _ _ _ (Dist.continuous_apply j)]
  classical
  simp [Selection.Dist.E,atom_apply]

omit [Nonempty Q] in
theorem atom_msg (i : Q) : message 1 (atom i) = factor 1 i := by
  ext j
  by_cases h : i = j <;> simp [factor,message,direction,atom_apply,h]

def seed (Q : Type) [Fintype Q] [Nonempty Q] [DecidableEq Q] (s : ℝ) : Rate Q :=
  s • draw (Dist.uniform Q) (factor 1)

theorem seed_valid (hs : 0 ≤ s) : Valid (seed Q s) q₀ := by
  refine (draw_valid _ (cap Q) fun i => ?_).scale hs
  rw [← atom_msg]
  have hh := slice_mem table_box (fun _ => atom i) 0
  rwa [first] at hh

theorem seed_match (d s : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    Same (seed Q s + messages (d/2) W₀ (erase Q r))
      (seed Q (s+d*r) + dummy Q (d*(1-r))) := by
  constructor
  intro f hf
  rw [Pi.add_apply,incoming,erase_eval hr (f:=fun x => f (message 1 x)) (hf.comp (message_ct 1))]
  simp only [constant,atom_msg,seed,Pi.add_apply,Pi.smul_apply,smul_eq_mul,draw,dummy,Selection.point]
  ring

theorem seed_update (hs : 0 ≤ s) :
    update p₀ (seed Q s) = erase Q (1 - exp (-s)) := by
  have h := seed_valid (Q:=Q) hs
  have hd : drift (seed Q s) = 1 := by
    simpa [marked,seed] using drift_one Q 2 s
  have hm : mass (seed Q s) = s := by
    simp [mass,seed,draw,Selection.Dist.const]
  refine av_ext fun f hf => ?_
  let g := fun x : Selection.Dist Q => f x - x.E (fun i => f (atom i))
  have hg : Continuous g := hf.sub (E_p_ct _)
  have hz (n : ℕ) (u : Q → ℝ) (hu : 0 ≤ u) (i : Q) :
      steps (seed Q s) n (weighted p₀ g) (u * factor 1 i) = 0 := by
    induction n generalizing u i with
    | zero =>
      have he : u * factor 1 i = (u i*q₀) • (atom i : Q → ℝ) := by
        ext j
        by_cases h : i = j <;> simp [factor,h,atom_apply]
      rw [steps_zero,he,weighted_scale _ _ (Dist.nn _) (mul_nonneg (hu _) (by positivity)),
        weighted_dist]
      simp [g,Selection.Dist.atom_E]
    | succ n ih =>
      rw [steps_succ]
      change s * (p₀).E (fun j => steps (seed Q s) n (weighted p₀ g) (u * factor 1 i * factor 1 j)) = 0
      have hnn : 0 ≤ factor 1 i := fun j => by
        by_cases h : i = j <;> simp [factor,h]
      simp only [ih _ (mul_nonneg hu hnn),Selection.Dist.const,mul_zero]
  have he : av (update p₀ (seed Q s)) g = exp (-s)*g p₀ := by
    rw [h.update_test _ hg,observe,hd,hm,mul_one,evolve,tsum_eq_single 0]
    · simp [series]
    intro n hn
    cases n with
    | zero => contradiction
    | succ n =>
      rw [series,steps_succ]
      simp only [seed,Pi.smul_apply,smul_eq_mul,draw] at *
      simp only [hz n _ (Dist.nn _),Selection.Dist.const,mul_zero,zero_div]
  unfold g at he
  rw [av_sub _ hf (E_p_ct _),(h.update_bary _).linear] at he
  have hr : 1-exp (-s) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith)),by linarith [exp_pos (-s)]⟩
  rw [erase_eval hr hf]
  linarith

def step (s d r : ℝ) := 1 - exp (-(s+d*r))

theorem erase_update (hs : 0 ≤ s) (hd : 0 ≤ d) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    response p₀ W₀ (d/2) (seed Q s) (erase Q r) = erase Q (step s d r) := by
  have h := seed_valid (Q:=Q) (add_nonneg hs (mul_nonneg hd hr.1))
  have ha := mul_nonneg hd (sub_nonneg.mpr hr.2)
  have hk := h.plus (dummy_valid Q ha (cap Q))
  rw [response,(seed_match d s hr).update_eq
    ((seed_valid hs).plus (messages_valid (cap Q) table_box (by positivity) _)) hk,
    step,← seed_update (add_nonneg hs (mul_nonneg hd hr.1))]
  refine av_ext fun f hf => ?_
  rw [hk.update_test _ hf,h.update_test _ hf,h.observe_dummy ha (growth_weighted _ hf)]

end Sparse.Potts
