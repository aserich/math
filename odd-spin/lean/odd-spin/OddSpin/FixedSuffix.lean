module
public import OddSpin.Turn

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Moving one of the independent uniform attachment coordinates -/

open Set
variable {T U : Shape} {n N i : ℕ} {m d t : ℝ} {F : Shape → Shape}

def Subcut (m : ℝ) (T U : Shape) := ∀ i j, m ≤ T i j → m ≤ U i j

lemma sub_born (h : Subcut m T U) (i : ℕ) :
    m ≤ born T i → m ≤ born U i := by
  by_cases hi : i=0
  · subst i; simp [born]
  have : Nonempty (Fin i) := ⟨⟨0,Nat.pos_of_ne_zero hi⟩⟩
  contrapose!
  intro h'
  apply (Finite.ciSup_lt_iff).mpr
  intro j
  exact lt_of_not_ge fun he => h'.not_ge ((h i j he).trans (born_ge j.isLt))

lemma sub_add (h : Subcut m T U) (n i : ℕ) (t : ℝ) :
    Subcut m (add T n i t) (add U n i t) := by
  have hm := sub_born h i
  intro j k
  have hj := h i j
  have hk := h i k
  have hjk := h j k
  unfold add
  split_ifs <;> simp_all only [le_min_iff,le_max_iff] <;> tauto

structure Suffix (n N : ℕ) (F : Shape → Shape) : Prop where
  map : Measurable F
  valid : ∀ T, Valid n T → Valid N (F T)
  cut : ∀ m T U, Subcut m T U → Subcut m (F T) (F U)

lemma Suffix.id (n : ℕ) : Suffix n n id :=
  ⟨measurable_id,fun _ h => h,fun _ _ _ h => h⟩

lemma Suffix.first (hf : Suffix (n+1) N F) (i : ℕ) (ht : t ∈ Icc (0:ℝ) 1) :
    Suffix n N (fun T => F (add T n i t)) :=
  ⟨hf.map.comp ((add_meas n i).comp (measurable_id.prodMk measurable_const)),
    fun _ h => hf.valid _ (h.add_valid i ht),fun _ _ _ h => hf.cut _ _ _ (sub_add h n i t)⟩

lemma Suffix.mono (hf : Suffix n N F) : Monotone F := by
  intro T U h i j
  exact hf.cut (T:=T) (U:=U) _ (fun a b hx => hx.trans (h a b)) i j le_rfl

lemma Suffix.equiv (hf : Suffix n N F) (h : ∀ i j, m ≤ T i j ↔ m ≤ U i j)
    (i j : ℕ) : m ≤ F T i j ↔ m ≤ F U i j :=
  ⟨hf.cut _ T U (fun _ _ => (h _ _).mp) i j,hf.cut _ U T (fun _ _ => (h _ _).mpr) i j⟩

lemma attach_slice (ht : Valid n T) (hf : Suffix (n+1) N F) (i : ℕ) :
    Slice (F (add T n i 0)) (F (add T n i 1)) (fun t => F (add T n i t)) := by
  have hq (m t : ℝ) (j : ℕ) :
      m ≤ min (T i j) (max (born T i) t) ↔
      m ≤ min (T i j) (max (born T i) (if m≤t then 1 else 0)) := by
    have hu := ht.le i j
    have hl := (ht.born_mem i).1
    simp only [le_min_iff,le_max_iff]
    split_ifs <;> grind
  intro t m a b
  have he : m ≤ F (add T n i t) a b ↔
      m ≤ F (add T n i (if m≤t then 1 else 0)) a b := by
    apply hf.equiv
    intro j k
    by_cases hj : j=n
    · subst j
      by_cases hk : k=n
      · simp [hk,add]
      rw [add_new hk,add_new hk,hq]
    by_cases hk : k=n
    · subst k; rw [add_rev hj,add_rev hj,hq]
    rw [add_old hj hk,add_old hj hk]
  rw [he]
  split <;> rfl

lemma add_mono (T : Shape) (n i : ℕ) {s t : ℝ} (h : s ≤ t) :
    add T n i s ≤ add T n i t := by
  intro j k
  unfold add
  dsimp only
  split_ifs <;> gcongr

lemma attachment {ms : List ℝ} {u : ℝ → ℝ}
    (hf : Suffix (n+1) N F) (ht : Valid n T) (i : ℕ)
    (hu : Measurable u) (h : ∀ t, |u t-t| ≤ d)
    (x : Spin ms) (hm : Levels m ms) :
    (∫ t, |readout x (F (add T n i (u t))) (Finset.range N) -
      readout x (F (add T n i t)) (Finset.range N)| ∂Replica.unit) ≤ (N:ℝ)^3*(2*d) :=
  moving_split (attach_slice ht hf i)
    (hf.map.comp ((add_meas n i).comp (measurable_const.prodMk measurable_id)))
    (hf.valid _ (ht.add_valid i (left_mem_Icc.mpr zero_le_one)))
    (hf.valid _ (ht.add_valid i (right_mem_Icc.mpr zero_le_one)))
    (hf.mono (add_mono _ _ _ zero_le_one)) hu h x hm (range_small _)


end
end OddSpin.Layer
