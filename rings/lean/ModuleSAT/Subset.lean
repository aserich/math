module
public import ModuleSAT.Pick
public import ModuleSAT.Realize

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F : Type} [AddCommGroup G] [AddCommGroup F] [Fintype G] [Fintype F]
  {k : ℕ} {p : Dist (G →+ F)} {q : Dist F} {w : Marks G F k} {n m h l j v : ℕ}
  {A B C : Instance G F k n m} {S T R : Finset (Fin m)} {r : Fin m}
  {J L : Finset (Finset (Fin m))} {V : Finset (Fin n)} {a b t u ε δ : ℝ}

theorem number_set (hc : S.card = l) :
    ∃ e : Fin l → Fin m, Function.Injective e ∧ univ.image e = S := by
  let f := (S.equivFinOfCardEq hc).symm
  refine ⟨Subtype.val ∘ f,Subtype.val_injective.comp f.injective,?_⟩
  ext i
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact (f j).property
  intro hi
  obtain ⟨j,h⟩ := f.surjective ⟨i,hi⟩
  exact mem_image.mpr ⟨j,mem_univ _,congrArg Subtype.val h⟩

section
omit [Fintype F] [Fintype G]

theorem selected_sat (B : Instance G F k n m) (e : Fin l → Fin m) (U : Finset (Fin l)) :
    solvable (B ∘ e) U ↔ solvable B (U.image e) := by
  simp [solvable,solves]

theorem selected_verts (B : Instance G F k n m) (e : Fin l → Fin m) (U : Finset (Fin l)) :
    verts (B ∘ e) U = verts B (U.image e) := by
  ext i
  simp [mem_verts,slots]

theorem selected_pattern (B : Instance G F k n m) {e : Fin l → Fin m}
    (he : Function.Injective e) (U : Finset (Fin l)) :
    pattern (B ∘ e) U ↔ pattern B (U.image e) := by
  rw [pattern,pattern,selected_verts,card_image_of_injective _ he,minimal,minimal,selected_sat]
  refine and_congr_left' (and_congr_right' ⟨?_,?_⟩)
  · intro h T ht
    obtain ⟨D,hd,rfl⟩ := subset_image_iff.mp ht.1
    exact (selected_sat B e _).mp (h _ ⟨hd,fun hh => ht.2 (image_mono e hh)⟩)
  intro h T ht
  exact (selected_sat B e _).mpr (h _ ⟨image_mono e ht.1,fun hh =>
    ht.2 ((image_subset_image_iff he).mp hh)⟩)

theorem pattern_local (h : ∀ i ∈ S, A i = B i) : pattern A S ↔ pattern B S := by
  obtain ⟨e,he,he'⟩ := number_set (show S.card = S.card from rfl)
  have he'' : A ∘ e = B ∘ e :=
    funext fun i => h _ (he' ▸ mem_image_of_mem e (mem_univ i))
  have hl := selected_pattern A he univ
  have hr := selected_pattern B he univ
  rw [he'',he'] at hl
  rw [he'] at hr
  exact hl.symm.trans hr

end

def systemLaw (w : Marks G F k) (q : Dist F) (n : ℕ) [NeZero n] (m : ℕ) :=
  iid (equations w q n) m

def hitRate (w : Marks G F k) (q : Dist F) (n : ℕ) [NeZero n] (l : ℕ) :=
  chance (systemLaw w q n l) (fun B => pattern B univ)

variable [NeZero n]

theorem pattern_away (w : Marks G F k) (q : Dist F) (hc : S.card = l)
    (H : Instance G F k n m → Prop)
    (hg : ∀ i ∈ S, ∀ B x, H (Function.update B i x) ↔ H B) :
    chance (systemLaw w q n m) (fun B => pattern B S ∧ H B) =
      hitRate w q n l * chance (systemLaw w q n m) H := by
  obtain ⟨e,he,hu⟩ := number_set hc
  have hh (B : Instance G F k n m) : pattern B S ↔ pattern (B ∘ e) univ := by
    rw [selected_pattern B he,hu]
  simp only [chance,hh,mask_and]
  exact iid_pick _ he (fun B => mask (pattern B univ)) (fun B => mask (H B))
    (fun i B x => congrArg mask (propext (hg _ (hu ▸ mem_image_of_mem e (mem_univ i)) _ _)))

theorem pattern_chance (w : Marks G F k) (q : Dist F) (hc : S.card = l) :
    chance (systemLaw w q n m) (fun B => pattern B S) = hitRate w q n l := by
  obtain ⟨e,he,hu⟩ := number_set hc
  exact (chance_congr _ fun B => (hu ▸ selected_pattern B he univ).symm).trans
    (chance_select _ he (fun B => pattern B univ))

end
end ModuleSAT

