module
public import OddSpin.ThermalLimit

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # A common refinement of finite grids 
Extra levels have deterministic children. -/

open Set Moment OneStep
variable {ms ns ls : List ℝ} {m u a : ℝ} {n : ℕ} {T : Shape} {S : Team}

inductive Pad : List ℝ → List ℝ → Type where
  | nil : Pad [] []
  | extra (m : ℝ) {ms ns} (e : Pad ms ns) : Pad ms (m::ns)
  | keep (m : ℝ) {ms ns} (e : Pad ms ns) : Pad (m::ms) (m::ns)

def Pad.refl : (ms : List ℝ) → Pad ms ms
  | [] => .nil
  | m::ms => .keep m (.refl ms)

def Pad.start : (ms : List ℝ) → Pad [] ms
  | [] => .nil
  | m::ms => .extra m (.start ms)

lemma ordered_ceiling (ho : ordered ms) : top ms ≤ 1 :=
  ((levels_of_ordered ho).ok (top ms) (by
    cases ms <;> simp [mesh,top]))

theorem merge_grids (h : ordered ms) (g : ordered ns) :
    ∃ ls, ordered ls ∧ top ls = min (top ms) (top ns) ∧
      Nonempty (Pad ms ls) ∧ Nonempty (Pad ns ls) := by
  induction ms generalizing ns with
  | nil => exact ⟨ns,g,(min_eq_right (ordered_ceiling g)).symm,⟨.start _⟩,⟨.refl _⟩⟩
  | cons m ms hi =>
    induction ns with
    | nil => exact ⟨_,h,(min_eq_left (ordered_ceiling h)).symm,⟨.refl _⟩,⟨.start _⟩⟩
    | cons u ns gi =>
      rcases le_total m u with he|he
      · obtain ⟨l,hl,ht,⟨i⟩,⟨j⟩⟩ := hi h.2.2 g
        have h₀ : m ≤ top l := ht.symm ▸ le_min h.2.1 he
        exact ⟨m::l,⟨h.1,h₀,hl⟩,(min_eq_left he).symm,⟨.keep m i⟩,⟨.extra m j⟩⟩
      obtain ⟨l,hl,ht,⟨i⟩,⟨j⟩⟩ := gi g.2.2
      have h₀ : u ≤ top l := ht.symm ▸ le_min he g.2.1
      exact ⟨u::l,⟨g.1,h₀,hl⟩,(min_eq_right he).symm,⟨.extra u i⟩,⟨.keep u j⟩⟩

def Pad.down : {ms ns : List ℝ} → Pad ms ns → Trial ms → Trial ns
  | _,_,.nil,x => x
  | _,_,.extra m e,x => delay m (e.down x)
  | _,_,.keep m e,x => node m ((kids x).map (fun z => e.down z))

def Pad.weights : {ms ns : List ℝ} → Pad ms ns → Hier ms → Hier ns
  | _,_,.nil,x => x
  | _,_,.extra _ e,x => Law.point (e.weights x)
  | _,_,.keep _ e,x => Law.map (fun z => e.weights z) x

lemma Pad.tags (e : Pad ms ns) (x : Trial ms) (h : |a| < 1) :
    encode h ns (e.down x) = e.weights (encode h ms x) := by
  induction e with
  | nil => rfl
  | extra m e ih => rw [down,encode_delay,weights,ih]
  | keep m e ih =>
    simp only [down,encode,kids_node,weights]
    apply Law.eq (by simp) (by simp)
    intro f
    simp only [Law.map_avg,ih]

lemma Pad.neutral (e : Pad ms ns) : e.weights (Kernel.unit ms) = Kernel.unit ns := by
  induction e with
  | nil => rfl
  | extra m e ih => rw [weights,unit_node,ih]
  | keep m e ih =>
    rw [unit_node,weights,unit_node]
    apply Law.eq (by simp) (by simp)
    intro f; simp [ih]

lemma Pad.product (e : Pad ms ns) (x y : Hier ms) :
    e.weights (fuse ms x y) = fuse ns (e.weights x) (e.weights y) := by
  induction e with
  | nil => rfl
  | extra m e ih =>
    simp only [weights,fuse_node,ih]
    apply Law.eq (by simp) (by simp)
    intro f; simp
  | keep m e ih =>
    simp only [weights,fuse_node]
    apply Law.eq (by simp) (by simp)
    intro f; simp only [Law.map_avg,Law.bind₂_avg,ih]

lemma Pad.copies (e : Pad ms ns) (x : Hier ms) (n : ℕ) :
    e.weights (Kernel.copies ms x n) = Kernel.copies ns (e.weights x) n := by
  induction n with
  | zero => exact e.neutral
  | succ n ih => rw [Kernel.copies,Kernel.copies,e.product,ih]



lemma Pad.cost (e : Pad ms ns) (x : Hier ms) :
    price ns (e.weights x) = price ms x := by
  induction e with
  | nil => rfl
  | extra m e ih =>
    simp only [price,weights,free,norm,Law.point_avg,Real.log_exp,ih]
    split
    · rfl
    · field_simp
  | keep m e ih => simp only [price,weights,free,norm,Law.map_avg,ih]

lemma Pad.renew (e : Pad ms ns) (x : Hier ms) :
    post ns (e.weights x) = e.down (post ms x) := by
  induction e with
  | nil => rfl
  | extra m e ih =>
    rw [weights,post,down,delay]
    congr 1
    apply Law.eq (by simp) (by simp)
    intro f
    simp only [Law.map_avg, weighted_eq,norm, Law.point_avg, ih]
    field_simp
  | @keep m ms ns e ih =>
    simp only [weights,post,down,kids_node]
    refine congrArg (node (X:=Bool) (ms:=ns++[1]) m) ?_
    apply Law.eq (by simp) (by simp)
    intro f
    simp only [Law.map_avg, weighted_eq,norm, e.cost, ih]

lemma nested_cut {U : Shape} (h : Valid n T) (g : Valid n U) (hm : m ≤ 1) (hu : u ≤ 1)
    (hcut : ∀ i j, m ≤ T i j → u ≤ U i j)
    (hs : smallSet n S) (f : Team → ℝ) :
    ∏ A ∈ parts U u S, ∏ B ∈ parts T m A, f B = ∏ B ∈ parts T m S, f B := by
  have hv := covers g hu hs
  have eq (A : Team) (ha : A ∈ parts U u S) (i : ℕ) (hi : i ∈ A) :
      cell T m A i = cell T m S i := by
    ext j
    simp only [mem_cell]
    refine ⟨fun hj => ⟨hv.sub _ ha hj.1,hj.2⟩,fun hj => ⟨?_,hj.2⟩⟩
    obtain ⟨l,_,he⟩ := Finset.mem_image.mp ha
    rw [← he] at hi ⊢
    exact mem_cell.mpr ⟨hj.1,g.lift (mem_cell.mp hi).2 (hcut _ _ hj.2)⟩
  have un : (parts U u S).biUnion (parts T m) = parts T m S := by
    ext B
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨A,ha,hb⟩
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb
      rw [eq _ ha _ hi]
      exact Finset.mem_image_of_mem _ (hv.sub _ ha hi)
    intro hb
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨A,ha,hi'⟩ := hv.all i hi
    exact ⟨A,ha,Finset.mem_image.mpr ⟨i,hi',eq _ ha _ hi'⟩⟩
  have dis : (↑(parts U u S) : Set Team).PairwiseDisjoint (parts T m) := by
    intro A ha B hb hne
    apply Finset.disjoint_left.mpr
    intro C hca hcb
    obtain ⟨i,hi⟩ := (covers h hm (hs.sub (part_sub ha))).ne _ hca
    exact hne (hv.eq A ha B hb i (part_sub hca hi) (part_sub hcb hi))
  rw [← Finset.prod_biUnion dis,un]

lemma nested_parts (h : Valid n T) (hm : m ≤ 1) (hu : u ≤ m)
    (hs : smallSet n S) (f : Team → ℝ) :
    ∏ A ∈ parts T u S, ∏ B ∈ parts T m A, f B = ∏ B ∈ parts T m S, f B :=
  nested_cut h h hm (hu.trans hm) (fun _ _ hx => hu.trans hx) hs f

lemma Pad.check (e : Pad ms ns) (h : Valid n T) (x : Trial ms)
    (hv : Levels u (ns++[1])) (hs : smallSet n S) (f : ℕ → Bool → ℝ) :
    test (e.down x) T S f = test x T S f := by
  induction e generalizing u S with
  | nil => rfl
  | @extra m ms ns e ih =>
    simp only [down,delay,test,kids_node,Law.point_avg]
    have hh := hv.2
    trans test (e.down x) T S f
    · cases ns <;> rw [test]
      · exact nested_parts h hh.2.le hh.1 hs _
      · exact nested_parts h hh.2.le hh.1 hs _
    exact ih x hh hs
  | keep m e ih =>
    simp only [down,test,kids_node,Law.map_avg]
    refine Finset.prod_congr rfl fun A ha => ?_
    exact congrArg (kids x).avg (funext fun z => ih z hv.2 (hs.sub (part_sub ha)))
end
end OddSpin.Layer
