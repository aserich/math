module
public import OddSpin.ProductJump

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # A variance budget for nested partitions -/

open Set OneStep
variable {T U : Shape} {n i : ℕ} {ms : List ℝ} {m u : ℝ} {S A B : Team}

def readout (x : Spin ms) (T : Shape) (S : Team) :=
  test x T S (fun _ => sign)

lemma read_bd (x : Spin ms) (T : Shape) (S : Team) : |readout x T S| ≤ 1 :=
  test_unit _ _ fun _ _ _ => (abs_sign _).le

lemma read_node (x : Spin (m::ms)) (T : Shape) (S : Team) :
    readout x T S = ∏ B ∈ parts T m S, (kids x).avg (fun y => readout y T B) := by
  rw [readout,test]
  rfl

lemma split_readout (x : Spin ms) (h : Valid n T) (hm : Levels m ms)
    (hs : smallSet n S) :
    ∏ A ∈ parts T m S, readout x T A = readout x T S := by
  cases ms with
  | nil => exact (covers h hm.le hs).prod (fun _ => sign (atom x))
  | cons u ms =>
    simp only [read_node]
    exact nested_parts h hm.2.le hm.1 hs _

lemma read_across (x : Spin (m::ms)) (h : Valid n T) (g : Valid n U) (le : T ≤ U)
    (hm : m≤1) (hs : smallSet n S) :
    readout x T S = ∏ B ∈ parts U m S, readout x T B := by
  simp only [read_node]
  exact (nested_cut h g hm hm (fun i j he => he.trans (le i j)) hs _).symm

def credit : {ms : List ℝ} → Spin ms → Shape → Team → ℕ → ℝ
  | [],_,_,_,_ => 0
  | m::_,x,T,S,i =>
    let A := cell T m S i
    A.card - ((kids x).avg (fun y => readout y T A))^2

lemma credit_le (x : Spin ms) (T : Shape) (S : Team) (i : ℕ) :
    credit x T S i ≤ S.card := by
  cases ms with
  | nil => simp [credit]
  | cons m ms =>
    rw [credit]
    apply (sub_le_self _ (sq_nonneg _)).trans
    exact_mod_cast Finset.card_filter_le S (fun j => m ≤ T i j)

lemma abs_sq {r : ℝ} (hr : |r| ≤ 1) : r^2 ≤ 1 :=
  (sq_abs r).symm.le.trans (pow_le_one₀ (abs_nonneg _) hr)

lemma nonneg_credit (x : Spin ms) (h : Valid n T) (hm : Allowed ms) (hs : smallSet n S)
    (hi : i ∈ S) : 0 ≤ credit x T S i := by
  cases ms with
  | nil => simp [credit]
  | cons m ms =>
    rw [credit]
    have ha : 1 ≤ (cell T m S i).card :=
      Finset.card_pos.mpr ⟨_,self h hm.head hi hs⟩
    have hh := avg_le (kids x) (fun y => read_bd y T (cell T m S i))
    exact sub_nonneg.mpr ((abs_sq hh).trans (by exact_mod_cast ha))

lemma finer_cell (_h : Valid n T) (g : Valid n U) (le : T ≤ U)
    (hb : B ∈ parts U m S) (hi : i ∈ B) : cell T m B i = cell T m S i := by
  ext j
  simp only [mem_cell]
  refine ⟨fun hj => ⟨part_sub hb hj.1,hj.2⟩,fun hj => ⟨?_,hj.2⟩⟩
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hb
  exact mem_cell.mpr ⟨hj.1,g.lift (mem_cell.mp hi).2 (hj.2.trans (le i j))⟩

lemma pass_credit (y : Spin ms) (h : Valid n T) (hm : Levels m ms)
    (hs : smallSet n B) (hi : i ∈ B) :
    credit y T B i ≤ (cell T m B i).card - (readout y T (cell T m B i))^2 := by
  let A := cell T m B i
  have hn : A.Nonempty := ⟨_,self h hm.le hi hs⟩
  have he := abs_sq (read_bd y T A)
  cases ms with
  | nil =>
    have hl : (1:ℝ) ≤ A.card := by exact_mod_cast (Finset.card_pos.mpr hn : 1 ≤ A.card)
    exact sub_nonneg.mpr (he.trans hl)
  | cons u ms =>
    have sub : cell T u B i ⊆ A :=
      fun _ hj => mem_cell.mpr ⟨(mem_cell.mp hj).1, hm.1.trans (mem_cell.mp hj).2⟩
    rcases (Finset.card_le_card sub).eq_or_lt with heq|hlt
    · have eq := Finset.eq_of_subset_of_card_le sub heq.ge
      have H : parts T u A = {A} := by
        rw [←eq]
        exact parts_single (fun _ h₁ _ h₂ => parts_mem h (Finset.mem_image_of_mem (cell T u B) hi)
          h₁ h₂) (eq.symm ▸ hn)
      change credit _ _ _ _ ≤ (A.card:ℝ) - (readout y T A)^2
      simp only [credit,eq,read_node y,H,Finset.prod_singleton,le_refl]
    have hl : ((cell T u B i).card:ℝ)+1 ≤ A.card := by exact_mod_cast hlt
    exact (sub_le_self _ (sq_nonneg _)).trans (by change ((cell T u B i).card:ℝ) ≤ (A.card:ℝ)-_; linarith)


end
end OddSpin.Layer
