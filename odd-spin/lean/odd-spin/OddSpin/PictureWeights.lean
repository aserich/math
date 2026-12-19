module
public import OddSpin.SpinSample

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Prescribed even moments as sampling without repetition -/
open Set Moment OneStep
variable {n N j l : ℕ} {T : Shape} {m : ℝ}

def subword (σ : Names) (n : ℕ) (s : Sample l) :=
  ∏ i ∈ Finset.range n, if hi : σ i < l then sign (s ⟨σ i,hi⟩) else 1

def readBlock (σ : Names) (n : ℕ) (j : ℕ) (b : Bool) :=
  if j ∈ (Finset.range n).image σ then sign b else 1

lemma eval_subword {σ : Names} (hv : ∀ i < n, σ i < l)
    (hi : InjOn σ (Iio n)) (s : Sample l) :
    evalWord (readBlock σ n) s = subword σ n s := by
  let f (i : ℕ) := if h : i < l then sign (s ⟨i,h⟩) else 1
  have hs : (Finset.range n).image σ ⊆ Finset.range l := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (hv i (Finset.mem_range.mp hi))
  have he : InjOn σ (Finset.range n) := by simpa using hi
  have h₀ : evalWord (readBlock σ n) s =
      ∏ i ∈ Finset.range l, if i ∈ (Finset.range n).image σ then f i else 1 := by
    rw [← Fin.prod_univ_eq_prod_range]
    simp [evalWord,f,readBlock]
  rw [h₀,← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hs,
    Finset.prod_image he]
  rfl

lemma read_subword {σ : Names} (ht : Valid l T) (hv : ∀ i < n, σ i < l)
    (hi : InjOn σ (Iio n)) (x : Record) :
    test x.mark T (Finset.range l) (readBlock σ n) =
    x.read n (pick n σ T) := by
  have hr : (Finset.range n).image σ ⊆ Finset.range l := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (hv i (Finset.mem_range.mp hi))
  have he : InjOn σ (Finset.range n) := by simpa using hi
  rw [test_restrict x.mark (levels_of_ordered x.grid).ok ht (range_small l) hr
    (fun i _ hh _ => by simp [readBlock,hh])]
  symm
  apply test_reindex _ he
  · intro i ha j hb
    exact pick_at (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)
  intro i ha a
  simp [readBlock,Finset.mem_image_of_mem σ ha]

lemma even_degree (hn : 0 < n) (he : Even n) : ∃ i, n = degree i := by
  obtain ⟨i,h⟩ := he
  exact ⟨i-1,by unfold degree; omega⟩

def Record.weights (x : Record) (m : ℝ) (V : Names) (s : Sample l) :=
  spinMass x.mark m V s

lemma read_weights (x : Record) (b : Labels n) (hn : 0 < n) (he : Even n)
    (hl : n ≤ l) (hm : m ∈ Ioo (0:ℝ) 1)
    {V σ : Names} (hv : ∀ i < n, σ i < l) (hi : InjOn σ (Iio n))
    (hh : ∀ i < n, ∀ j < n, (labels b i = labels b j ↔ V (σ i) = V (σ j))) :
    ∑ s : Sample l, x.weights m V s * subword σ n s =
      given n m (labels b) (Tree.raw x.box n) := by
  rw [← given_sample hn hl hm hv hi hh (raw_meas x.cube n) (raw_bd x.cube n)]
  simp only [Record.weights,←eval_subword hv hi]
  rw [given_test x.mark (levels_of_ordered x.grid).ok]
  apply given_congr
  intro T ht _
  rw [read_subword ht hv hi]
  obtain ⟨i,rfl⟩ := even_degree hn he
  exact (coord_raw x.mark sign i (ht.pick_valid hv)).symm

def unfoldImage {N : ℕ} (s : Sample (N*N)) : Picture N :=
  fun i j => !s ⟨i.val*N+j.val,by
    refine (Nat.add_lt_add_left j.isLt _).trans_le ?_
    rw [←Nat.succ_mul]; exact Nat.mul_le_mul_right N i.isLt⟩

lemma word_subword (b : Labels n) (g k : Fin n → Fin N) (s : Sample (N*N)) :
    word b g k (unfoldImage s) = subword (rename b g k) n s := by
  rw [subword,←Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl
  intro i _
  rw [dite_eq_left (rename_small b g k i i.isLt)]
  have e : (⟨rename b g k i,rename_small b g k i i.isLt⟩:Fin (N*N)) = ⟨(g (b i)).val*N+(k i).val,
    (rename_at b g k i i.isLt) ▸ rename_small b g k i i.isLt⟩ := Fin.ext (rename_at _ _ _ _ _)
  rw [e]
  exact (show ∀ z, spinBit (!z) = sign z from fun z => by cases z <;> rfl) _


end
end OddSpin.Layer
