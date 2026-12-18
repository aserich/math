module
public import Selection.Projection

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L : Rate Q} {R : Rate (Config Q n)}
variable {q : Dist (Config Q n)} {ρ : Trial (Config Q n)} {v : Q → ℝ}
variable {K : Rate Q} {N m d : ℕ} {h δ s : ℝ}
variable {U : Rate (Config Q (n+1))} {T B : ℝ}

abbrev Copies (Q : Type) (n : ℕ) := Config Q (n+1) ⊕ Q

def pairMark (W : Config Q k → ℝ) (q : Dist (Config Q n)) (j : Fin k)
    (w : Links n k) : Copies Q n → ℝ :=
  Sum.elim (singleMark W j w) (slice W (marg q ∘ w) j)

def echo (u : Config Q (n+1) → ℝ) : Copies Q n → ℝ := Sum.elim u 1

omit [Fintype Q] in
theorem echo_ct : Continuous (echo (Q := Q) (n := n)) := by
  apply continuous_pi
  rintro (z|c)
  · exact continuous_apply _
  exact continuous_const

omit [Fintype Q] in
theorem echo_valid (l : Valid U b) : Valid (push U echo) b := by
  refine ⟨l.push_map echo_ct,l.ge,Supports.push_map l.supp echo_ct ?_⟩
  intro u hu y
  cases y with
  | inl z => exact hu z
  | inr c => exact ⟨zero_le_one,l.ge⟩

theorem pairMark_mem (H : Window W a b) (q : Dist (Config Q n)) (j : Fin k) (w : Links n k) :
    pairMark W q j w ∈ box _ 0 b := by
  rintro (z|c)
  · exact H.bound _
  exact slice_mem H.bound (marg q ∘ w) j c

theorem pairMark_diff (W : Config Q k → ℝ) (q : Dist (Config Q n)) (j : Fin k)
    (w : Links n k) (c : Q) (z : Config Q n) :
    pairMark W q j w (.inl (Fin.cons c z)) - pairMark W q j w (.inr c) =
    discrepancy (held W j c) q w z := by
  change singleMark W j w (Fin.cons c z) - slice W (marg q ∘ w) j c = _
  rw [single_old,slice_as_mean]
  rfl

variable [NeZero n]

def inserted (W : Config Q k → ℝ) (s : ℝ) (L : Rate Q) (U : Rate (Config Q (n+1))) :=
  pull L fresh + singles n W s + U

def predicted (W : Config Q k → ℝ) (s : ℝ) (L : Rate Q) (q : Dist (Config Q n)) :=
  L + messages s W (empirical q)

def paired (W : Config Q k → ℝ) (s : ℝ) (L : Rate Q) (U : Rate (Config Q (n+1)))
    (q : Dist (Config Q n)) : Rate (Copies Q n) :=
  pull L (Sum.elim fresh id) + slotRate s (pairMark W q) + push U echo

omit [Fintype Q] in
theorem Window.insert_valid (H : Window W a b) (hs : 0 ≤ s) (l : Valid L b) (u : Valid U b) :
    Valid (inserted W s L U) b :=
  ((l.pull fresh).plus (H.singles_valid hs n)).plus u

theorem Window.predict_valid (H : Window W a b) (hs : 0 ≤ s) (l : Valid L b)
    (q : Dist (Config Q n)) : Valid (predicted W s L q) b :=
  l.plus (messages_valid H.one H.bound hs _)

theorem Window.pair_valid (H : Window W a b) (hs : 0 ≤ s) (l : Valid L b) (u : Valid U b)
    (q : Dist (Config Q n)) : Valid (paired W s L U q) b :=
  ((l.pull _).plus (slotRate_valid hs H.one (pairMark_mem H q))).plus (echo_valid u)

theorem paired_mass (W : Config Q k → ℝ) (s : ℝ) (L : Rate Q)
    (U : Rate (Config Q (n+1))) (q : Dist (Config Q n)) :
    mass (paired W s L U q) = mass L + s*k + mass U := by
  simp only [paired,mass_add,pull_mass,slot_mass,mass_push]

theorem paired_actual (W : Config Q k → ℝ) (s : ℝ) (L : Rate Q)
    (U : Rate (Config Q (n+1))) (q : Dist (Config Q n)) :
    pull (paired W s L U q) Sum.inl = inserted W s L U := by
  funext f
  simp only [paired,pull_apply,Pi.add_apply,slot_apply,inserted,singles]
  rfl

theorem predicted_slot (W : Config Q k → ℝ) (s : ℝ) (q : Dist (Config Q n))
    {f : (Q → ℝ) → ℝ} (hf : Continuous f) :
    slotRate s (pairMark W q) (fun v => f (v ∘ Sum.inr)) = messages s W (empirical q) f := by
  rw [slot_apply,messages]
  refine congrArg (s * ·) (sum_congr rfl fun j _ => ?_)
  have he := batch_law_eq (marg q 0) (uni n) (marg q) k
    (g := fun w => f (slice W w j)) (hf.comp (slice_u W j))
  rw [uni,batch_uniform] at he
  exact he.symm

theorem paired_ideal (W : Config Q k → ℝ) (s : ℝ) (L : Rate Q)
    (u : Valid U b) (q : Dist (Config Q n)) :
    Same (pull (paired W s L U q) Sum.inr) (predicted W s L q + dummy Q (mass U)) := by
  refine ⟨fun f hf => ?_⟩
  rw [pull_apply,paired,Pi.add_apply,Pi.add_apply,predicted_slot W s q hf]
  have he : push U echo (fun v => f (v ∘ Sum.inr)) = dummy Q (mass U) f := by
    change U (fun _ => f 1) = mass U * f 1
    rw [u.const,mul_comm]
  rw [he]
  rfl

omit [Fintype Q] in
theorem full_insertion (n : ℕ) [NeZero n] (W : Config Q k → ℝ) (T : ℝ) (L : Rate Q) :
    full (n+1) W T L = pull (full n W (earlier k T n) L) old +
      inserted W (earlier k T n) L (restRate n W T) := by
  rw [full,full,split_graph,sites_succ,pull_add,inserted]
  abel

end
end Selection

