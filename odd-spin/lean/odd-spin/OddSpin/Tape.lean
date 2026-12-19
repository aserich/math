module
public import OddSpin.BranchSets

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Reading a finite set of levels -/
variable {n : ℕ} {ms : List ℝ} {T U : Shape} {f : Shape → ℝ}

abbrev Key (n : ℕ) (ms : List ℝ) :=
  Fin ms.length → Fin n → Fin n → Bool

def tape (n : ℕ) (ms : List ℝ) (T : Shape) : Key n ms :=
  fun a i j => decide (ms.get a ≤ T i j)

lemma tape_meas (n : ℕ) (ms : List ℝ) : Measurable (tape n ms) := by
  refine measurable_pi_iff.mpr fun _ => measurable_pi_iff.mpr fun i =>
    measurable_pi_iff.mpr fun j => ?_
  apply measurable_to_countable'
  intro b
  cases b
  · simp only [Set.preimage,Set.mem_singleton_iff,tape,decide_eq_false_iff_not,not_le]
    exact measurableSet_lt (by fun_prop) measurable_const
  · simp only [Set.preimage,Set.mem_singleton_iff,tape,decide_eq_true_eq]
    exact measurableSet_le measurable_const (by fun_prop)

def EqualAt (n : ℕ) (ms : List ℝ) (T U : Shape) :=
  ∀ a ∈ ms, ∀ i < n, ∀ j < n, (a ≤ T i j ↔ a ≤ U i j)

def Reads (n : ℕ) (ms : List ℝ) (f : Shape → ℝ) :=
  ∀ T U, EqualAt n ms T U → f T = f U

lemma tape_agree (h : tape n ms T = tape n ms U) : EqualAt n ms T U := by
  intro a ha i hi j hj
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp ha
  have he := congrFun (congrFun (congrFun h k) ⟨i,hi⟩) ⟨j,hj⟩
  simpa only [tape,decide_eq_decide] using he

abbrev Values (n : ℕ) (ms : List ℝ) := Set.range (tape n ms)
def ticket (n : ℕ) (ms : List ℝ) (T : Shape) : Values n ms := ⟨tape n ms T,T,rfl⟩
def decode (s : Values n ms) : Shape := s.2.choose

lemma ticket_meas (n : ℕ) (ms : List ℝ) : Measurable (ticket n ms) :=
  (tape_meas n ms).subtype_mk

lemma Reads.recover (h : Reads n ms f) (T : Shape) :
    f (decode (ticket n ms T)) = f T :=
  h _ _ (tape_agree (ticket n ms T).property.choose_spec)

lemma Reads.meas (h : Reads n ms f) : Measurable f :=
  (show (fun s => f (decode s)) ∘ ticket n ms = f from funext h.recover) ▸
    (measurable_of_finite _).comp (ticket_meas n ms)

lemma Reads.bound (h : Reads n ms f) : ∃ C, ∀ T, |f T| ≤ C := by
  obtain ⟨C,hC⟩ := (Set.finite_range (fun s : Values n ms => |f (decode s)|)).bddAbove
  exact ⟨C,fun T => by simpa only [h.recover] using hC (Set.mem_range_self (ticket n ms T))⟩

lemma Reads.int (h : Reads n ms f) (μ : Measure Shape) [IsFiniteMeasure μ] :
    Integrable f μ := by
  obtain ⟨C,hC⟩ := h.bound
  exact Integrable.of_bound h.meas.aestronglyMeasurable C
    (Eventually.of_forall fun T => (Real.norm_eq_abs _).trans_le (hC T))

lemma Reads.grow {l : ℕ} {us : List ℝ} (h : Reads n ms f) (hl : n ≤ l)
    (hs : ∀ m ∈ ms, m ∈ us) : Reads l us f :=
  fun T U ht => h T U fun m hm i hi j hj =>
    ht m (hs m hm) i (hi.trans_le hl) j (hj.trans_le hl)

lemma Reads.add {g : Shape → ℝ} (h : Reads n ms f) (hg : Reads n ms g) :
    Reads n ms (fun T => f T + g T) := fun _ _ hh => congrArg₂ _ (h _ _ hh) (hg _ _ hh)

lemma Reads.mul {g : Shape → ℝ} (h : Reads n ms f) (hg : Reads n ms g) :
    Reads n ms (fun T => f T * g T) := fun _ _ hh => congrArg₂ _ (h _ _ hh) (hg _ _ hh)


end
end OddSpin.Layer
