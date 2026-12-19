module
public import ModuleSAT.Reroute

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  {p q : Dist X} {r : Dist Y} {a b c s t u ε δ : ℝ} {n m k l d j : ℕ}

structure Near (p q : Dist X) (s : ℝ) : Prop where
  nn : 0 ≤ s
  bound : ∀ {b : ℝ}, 0 ≤ b → ∀ {f : X → ℝ}, (∀ x, |f x| ≤ b) → |p.E f - q.E f| ≤ b * s

theorem Near.symm (h : Near p q s) : Near q p s :=
  ⟨h.nn,fun {_} hb {f} hf => (abs_sub_comm (q.E f) (p.E f)).le.trans (h.bound hb hf)⟩

theorem Near.iid_bound (h : Near p q s) (k : ℕ) {f : Config X k → ℝ}
    (hb : 0 ≤ b) (hf : ∀ z, |f z| ≤ b) :
    |(iid p k).E f - (iid q k).E f| ≤ b * k * s := by
  have he {p q : Dist X} (hh : Near q p s) : (iid p k).E f - (iid q k).E f ≤ b * k * s := by
    refine le_trans (weave_est q p f (fun _ => b*s) ?_) ?_
    · intro i S _
      apply weave_le
      intro z
      exact (le_abs_self _).trans (hh.symm.bound hb (fun _ => hf _))
    simp
    ring_nf
    exact le_rfl
  rw [abs_le]
  exact ⟨by linarith [he h],he h.symm⟩

theorem Near.prod (h : Near p q s) (r : Dist Y) :
    Near (r.prod p) (r.prod q) s := by
  refine ⟨h.nn,?_⟩
  intro b hb f hf
  rw [Dist.prod_E,Dist.prod_E,← Dist.sub]
  exact r.abs_bound fun _ => h.bound hb fun _ => hf _

structure Tame (f : Dist X → ℝ) (a : ℝ) : Prop where
  nn : 0 ≤ a
  size : ∀ p, |f p| ≤ a
  close : ∀ {p q b}, Near p q b → |f p - f q| ≤ a * b

variable {f g : Dist X → ℝ}

theorem Tame.up (h : Tame f a) (ha : a ≤ b) : Tame f b :=
  ⟨h.nn.trans ha,fun _ => (h.size _).trans ha,
    fun he => (h.close he).trans (mul_le_mul_of_nonneg_right ha he.nn)⟩

theorem Tame.const (a : ℝ) : Tame (fun _ : Dist X => a) |a| :=
  ⟨abs_nonneg _,fun _ => le_rfl,fun h => by
    rw [sub_self,abs_zero]
    exact mul_nonneg (abs_nonneg _) h.nn⟩

theorem Tame.test (f : X → ℝ) (hb : 0 ≤ b) (hf : ∀ x, |f x| ≤ b) :
    Tame (fun p : Dist X => p.E f) b :=
  ⟨hb,fun p => p.abs_bound hf,fun h => h.bound hb hf⟩

theorem Tame.sub (h : Tame f a) (h' : Tame g b) :
    Tame (fun p => f p - g p) (a+b) := by
  refine ⟨add_nonneg h.nn h'.nn,fun p => (abs_sub _ _).trans (add_le_add (h.size p) (h'.size p)),?_⟩
  intro p q d he
  rw [sub_sub_sub_comm,add_mul]
  exact (abs_sub _ _).trans (add_le_add (h.close he) (h'.close he))

theorem Tame.mul (h : Tame f a) (h' : Tame g b) :
    Tame (fun p => f p * g p) (2*a*b) := by
  have ha := h.nn
  have hb := h'.nn
  refine ⟨by positivity,fun p => ?_,?_⟩
  · rw [abs_mul]
    exact (mul_le_mul (h.size _) (h'.size _) (abs_nonneg _) ha).trans
      (by nlinarith [mul_nonneg ha hb])
  intro p q d he
  rw [show f p * g p - f q * g q = (f p-f q)*g p + f q*(g p-g q) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have hd := he.nn
  linarith [mul_le_mul (h.close he) (h'.size p) (abs_nonneg _) (mul_nonneg ha hd),
    mul_le_mul (h.size q) (h'.close he) (abs_nonneg _) ha]

theorem Tame.rows (r : Dist Y) {f : Y → Config X k → ℝ} (hb : 0 ≤ b)
    (hf : ∀ a z, |f a z| ≤ b) :
    Tame (fun p => r.E fun a => (iid p k).E (f a)) (b * (k+1:ℝ)) := by
  refine ⟨by positivity,fun p => ?_,?_⟩
  · exact (r.abs_bound fun _ => Dist.abs_bound _ (hf _)).trans (by
      nlinarith [mul_nonneg hb (Nat.cast_nonneg (α := ℝ) k)])
  intro p q s h
  rw [← Dist.sub]
  refine (r.abs_bound (fun a => h.iid_bound k hb (hf a))).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hb) h.nn

end
end ModuleSAT

