module
public import OddSpin.Tower

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Multilinearity and marginalization of path tests -/

variable {X : Type} {ms : List ℝ} {S R A : Team} {m : ℝ} {n i : ℕ}
  {T U : Shape} {f g : ℕ → X → ℝ}

def Allowed (ms : List ℝ) := ∀ m ∈ ms, m ≤ 1

lemma Allowed.tail (h : Allowed (m::ms)) : Allowed ms :=
  fun t ht => h t (List.mem_cons_of_mem m ht)
lemma Allowed.head (h : Allowed (m::ms)) : m ≤ 1 := h m List.mem_cons_self

lemma agree_test (x : Tower X ms) (T : Shape) (he : ∀ i ∈ S, ∀ a, f i a = g i a) :
    test x T S f = test x T S g :=
  test_congr x (fun _ _ _ _ _ _ => Iff.rfl) he

lemma avg_le (P : Law X) {g : X → ℝ} {c : ℝ} (h : ∀ x, |g x| ≤ c) :
    |P.avg g| ≤ c := by
  nth_rw 1 [← P.const c]
  unfold Law.avg
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [abs_mul,abs_of_pos (P.pos i)]; gcongr; exacts [(P.pos i).le,h _])

lemma test_le (x : Tower X ms) (hm : Allowed ms) (hT : Valid n T)
    (hs : smallSet n S) (b : ℕ → ℝ) (hf : ∀ i ∈ S, ∀ z, |f i z| ≤ b i) :
    |test x T S f| ≤ ∏ i ∈ S, b i := by
  induction ms generalizing S with
  | nil =>
    rw [test,Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ hi => hf _ hi _)
  | cons m ms ih =>
    have h := covers hT hm.head hs
    rw [test,Finset.abs_prod,← h.prod b]
    refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun A ha => avg_le _ fun y =>
      ih y hm.tail (hs.sub (h.sub A ha)) (fun i hi => hf i (h.sub A ha hi)))

lemma test_unit (x : Tower X ms) (T : Shape) (hf : ∀ i ∈ S, ∀ z, |f i z| ≤ 1) :
    |test x T S f| ≤ 1 := by
  induction ms generalizing S with
  | nil =>
    rw [test,Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ hi => hf _ hi _)
  | cons m ms ih =>
    rw [test,Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ ha => avg_le _ fun y =>
      ih y (fun i hi => hf i (part_sub ha hi)))

lemma test_one (x : Tower X ms) (T : Shape) (S : Team) :
    test x T S (fun _ _ => 1) = 1 := by
  induction ms generalizing S with
  | nil => simp [test]
  | cons m ms ih => simp [test,ih]

lemma test_single (x : Tower X ms) (hm : Allowed ms) (h : Valid n T) (hi : i < n)
    (f : ℕ → X → ℝ) : test x T {i} f = mean x (f i) := by
  induction ms with
  | nil => simp [test,mean]
  | cons m ms ih =>
    have he : parts T m {i} = {{i}} := parts_single (by
      simpa using (hm.head.trans_eq (h.refl hi).symm)) (by simp)
    simp only [test,he,Finset.prod_singleton,mean,ih _ hm.tail]

lemma test_reindex (x : Tower X ms) {σ : ℕ → ℕ} (hi : Set.InjOn σ S)
    (he : ∀ i ∈ S, ∀ j ∈ S, T i j = U (σ i) (σ j))
    (hf : ∀ i ∈ S, ∀ a, f i a = g (σ i) a) :
    test x T S f = test x U (S.image σ) g := by
  induction ms generalizing S with
  | nil =>
    rw [test,test,Finset.prod_image hi]
    exact Finset.prod_congr rfl fun i hi => hf i hi _
  | cons m ms ih =>
    have hv : ∀ i ∈ S, ∀ j ∈ S, (m ≤ T i j ↔ m ≤ U (σ i) (σ j)) :=
      fun i hi j hj => by rw [he i hi j hj]
    rw [test,test,← image_parts hv,Finset.prod_image (inj_parts hi)]
    apply Finset.prod_congr rfl
    intro A hA
    apply Law.congr
    intro _
    exact ih _ (hi.mono (Finset.coe_subset.mpr (part_sub hA)))
      (fun i hi j hj => he i (part_sub hA hi) j (part_sub hA hj))
      (fun i hi => hf i (part_sub hA hi))

lemma inter_parts (h : Valid n T) (hm : m ≤ 1) (hs : smallSet n S)
    (hr : R ⊆ S) (F : Team → ℝ) (he : F ∅ = 1) :
    ∏ A ∈ parts T m S, F (A ∩ R) = ∏ B ∈ parts T m R, F B := by
  have c := covers h hm hs
  have eq (A) (ha : A ∈ parts T m S) (i) (hi : i ∈ A ∩ R) :
      A ∩ R = cell T m R i := by
    obtain ⟨hi,hj⟩ := Finset.mem_inter.mp hi
    rw [(part_iff h hm hs (hr hj)).mp ⟨ha,hi⟩]
    ext l
    simp only [Finset.mem_inter,mem_cell]
    exact ⟨fun hh => ⟨hh.2,hh.1.2⟩,fun hh => ⟨⟨hr hh.1,hh.2⟩,hh.1⟩⟩
  have ne (A) (hA : F (A ∩ R) ≠ 1) : (A ∩ R).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (fun ha => hA (ha.symm ▸ he))
  apply Finset.prod_bij_ne_one (fun A _ _ => A ∩ R) _ _ _ (fun _ _ _ => rfl)
  · intro A ha hA
    obtain ⟨i,hi⟩ := ne A hA
    rw [eq _ ha _ hi]
    exact Finset.mem_image_of_mem _ (Finset.mem_inter.mp hi).2
  · intro A ha hA B hb _ hh
    obtain ⟨i,hi⟩ := ne A hA
    exact c.eq A ha B hb i (Finset.mem_inter.mp hi).1
      (Finset.mem_inter.mp (hh ▸ hi : i ∈ B ∩ R)).1
  · intro B hb hB
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨A,ha,hi'⟩ := c.all i (hr hi)
    have hu := eq _ ha i (Finset.mem_inter.mpr ⟨hi',hi⟩)
    exact ⟨A,ha,hu.symm ▸ hB,hu⟩

lemma test_restrict (x : Tower X ms) (hm : Allowed ms) (h : Valid n T) (hs : smallSet n S)
    (hr : R ⊆ S) (hf : ∀ i ∈ S, i ∉ R → ∀ a, f i a = 1) :
    test x T S f = test x T R f := by
  induction ms generalizing S R with
  | nil =>
    rw [test,test]
    exact (Finset.prod_subset hr (fun i hi h' => hf i hi h' _)).symm
  | cons m ms ih =>
    rw [test,test,← inter_parts h hm.head hs hr _ (by simp)]
    refine Finset.prod_congr rfl fun A ha => Law.congr _ (fun _ =>
      ih _ hm.tail (hs.sub (part_sub ha)) Finset.inter_subset_left ?_)
    intro i hi hn
    exact hf _ (part_sub ha hi) (fun h' => hn (Finset.mem_inter.mpr ⟨hi,h'⟩))


end
end OddSpin.Layer
