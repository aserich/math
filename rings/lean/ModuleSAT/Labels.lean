module
public import ModuleSAT.Subset

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F : Type} [AddCommGroup G] [AddCommGroup F] [Fintype G] [Fintype F]
  {k : ℕ} {p : Dist (G →+ F)} {q : Dist F} {w : Marks G F k} {n m h l j v : ℕ}
  {A B C : Instance G F k n m} {S T R : Finset (Fin m)} {r : Fin m}
  {J L : Finset (Finset (Fin m))} {V : Finset (Fin n)} {a b t u ε δ : ℝ}
  {f : Fin v → Fin n} {D : Instance G F k v m}

def label (f : Fin v → Fin n) (D : Instance G F k v m) : Instance G F k n m :=
  fun i => (((D i).1.1,f ∘ slots D i),(D i).2)

section
omit [Fintype F] [Fintype G]

theorem label_verts (f : Fin v → Fin n) (D : Instance G F k v m) (S : Finset (Fin m)) :
    verts (label f D) S = (verts D S).image f := by
  ext i
  constructor
  · intro h
    obtain ⟨r,hr,j,rfl⟩ := mem_verts.mp h
    exact mem_image.mpr ⟨_,slot_end D hr j,rfl⟩
  intro h
  obtain ⟨t,ht,rfl⟩ := mem_image.mp h
  obtain ⟨r,hr,j,rfl⟩ := mem_verts.mp ht
  exact mem_verts.mpr ⟨r,hr,j,rfl⟩

theorem label_sat (hf : Function.Injective f) (D : Instance G F k v m) (S : Finset (Fin m)) :
    solvable (label f D) S ↔ solvable D S := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x ∘ f,hx⟩
  rintro ⟨x,hx⟩
  refine ⟨Function.extend f x (fun _ => 0),fun i hi => Eq.trans ?_ (hx _ hi)⟩
  change ∑ j, (D i).1.1 j (Function.extend f x (fun _ => 0) (f (slots D i j))) = _
  simp [hf.extend_apply,lin,slots]

theorem label_pattern (hf : Function.Injective f) (D : Instance G F k v m) (S : Finset (Fin m)) :
    pattern (label f D) S ↔ pattern D S := by
  simp only [pattern,minimal,label_sat hf,label_verts,card_image_of_injective _ hf]

theorem label_inj (hf : Function.Injective f) :
    Function.Injective (label (m := m) (F := F) (G := G) (k := k) f) := by
  intro D E he
  funext i
  have hh := congrFun he i
  simp only [label,Prod.mk.injEq,funext_iff,Function.comp_apply,hf.eq_iff] at hh
  exact Prod.ext (Prod.ext (funext hh.1.1) (funext hh.1.2)) hh.2

theorem label_range (h : verts B univ = univ.image f) :
    B ∈ Set.range (label f) := by
  have he (r : Fin m) (j : Fin k) : ∃ t, f t = slots B r j := by
    have hh := slot_end B (mem_univ r) j
    rw [h] at hh
    simpa using hh
  choose x hx using he
  exact ⟨fun r => (((B r).1.1,x r),(B r).2),
    funext fun r => Prod.ext (Prod.ext rfl (funext (hx r))) rfl⟩

end

variable [NeZero v] [NeZero n]

theorem label_weight (w : Marks G F k) (q : Dist F) (f : Fin v → Fin n)
    (D : Instance G F k v m) :
    systemLaw w q n m (label f D) = (v / (n:ℝ))^(k*m) * systemLaw w q v m D := by
  have hh : (v / (n:ℝ))^(k*m) = ∏ _ : Fin m, (v / (n:ℝ))^k := by
    simp [pow_mul]
  change (∏ i, equations w q n (label f D i)) = _ * (∏ i, equations w q v (D i))
  rw [hh,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  simp only [equations,rowLaw,Dist.prod_apply,label,iid,uniform_at,prod_const,card_univ,
    Fintype.card_fin]
  have hv : (v:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne v)
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  simp only [div_pow,one_pow]
  field_simp

end
end ModuleSAT

