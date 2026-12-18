module
public import UE.JoinDefs

@[expose] public section
namespace UE.Repair
open Real Finset Filter Topology Function
open scoped Classical
noncomputable section
variable {V X : Type} {m k K D n : ℕ}

theorem join {i : V} {y z : Table V m k} (hy : ∀ e j, y e j ≠ i)
    (hs : (hits i z).card ≤ D) (hr : ¬ repeatAt i z)
    (hb : ∀ e, ¬ bad i y K (z e)) (hc : ¬ clash i (support y K) z) :
    Free (overlay i y z) (D*K+1) i := by
  let L := hits i z
  let H := support y K
  let x := overlay i y z
  have yes (e) (he : e ∈ L) : x e = z e := ite_eq_left (mem_filter.mp he).2
  have no (e) (he : e ∉ L) : x e = y e :=
    ite_eq_right fun h => he (mem_filter.mpr ⟨mem_univ _,h⟩)
  have pick (e : Fin m) (he : e ∈ L) :
      ∃ h, z e h ≠ i ∧ Loose y (z e h) (H (z e h)) := by
    obtain ⟨j,hj⟩ := (mem_filter.mp he).2
    by_contra! h
    apply hb e
    refine ⟨j,hj,fun l hl => ?_⟩
    have hu : z e l ≠ i := fun hh => hr ⟨e,j,l,Ne.symm hl,hj,hh⟩
    exact ⟨hu,fun hf => h l hu (by unfold H support; rw [dite_eq_left hf]; exact hf.choose_spec.2)⟩
  let a := fun e => if he : e ∈ L then H (z e (pick e he).choose) else ∅
  let T := insert i (L.biUnion a)
  refine ⟨T,?_,mem_insert_self ..,?_⟩
  · apply (card_insert_le ..).trans
    apply Nat.add_le_add_right
    refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => K) ?_).trans ?_)
    · intro e he
      simp only [a,dite_eq_left he]
      exact supp_small ..
    simpa using Nat.mul_le_mul_right K hs
  have src (v) (hv : v ∈ T) (hn : v ≠ i) : ∃ e ∈ L, v ∈ a e :=
    mem_biUnion.mp ((mem_insert.mp hv).resolve_left hn)
  have sub (e) (he : e ∈ L) {v} (hv : v ∈ a e) : v ∈ T :=
    mem_insert_of_mem (mem_biUnion.mpr ⟨e,he,hv⟩)

  have single (e) (he : e ∈ L) (f) (hf : f ∈ L) (l) (hl : z f l ≠ i)
      (hm : z f l ∈ a e) : f = e ∧ l = (pick e he).choose := by
    obtain ⟨j,hj⟩ := (mem_filter.mp he).2
    obtain ⟨p,hp⟩ := (mem_filter.mp hf).2
    have hne := (pick e he).choose_spec.1
    have h1 : j ≠ (pick e he).choose := fun eq => hne (eq ▸ hj)
    have h2 : p ≠ l := fun eq => hl (eq ▸ hp)
    simp only [a,dite_eq_left he] at hm
    by_contra! h
    exact hc ⟨e,f,j,_,p,l,h1,h2,or_iff_not_imp_left.mpr
      (fun heq => Ne.symm (h (not_not.mp heq).symm)),hj,hp,hm⟩
  intro I hi
  by_cases old : ∃ f ∈ I \ L, ∃ l, y f l ∈ T
  · obtain ⟨f,hf,l,hl⟩ := old
    obtain ⟨e,he,ha⟩ := src _ hl (hy f l)
    simp only [a,dite_eq_left he] at ha
    obtain ⟨v,hv,hn,r,hr,j,hj,h1⟩ := (pick e he).choose_spec.2.2 (I \ L) ⟨f,hf,l,ha⟩
    have hv' : v ∈ a e := by simpa only [a,dite_eq_left he] using hv
    refine ⟨v, sub _ he hv', by rw [← hj]; exact hy r j, r, (mem_sdiff.mp hr).1,j,?_,?_⟩
    · change x r j = v
      rw [no _ (mem_sdiff.mp hr).2,hj]
    intro b hb u hu
    change x b u = v at hu
    by_cases h : b ∈ L
    · rw [yes _ h] at hu
      have hh := single e he b h u (by rw [hu,← hj]; exact hy r j) (hu.symm ▸ hv')
      rw [hh.1,hh.2] at hu
      exact False.elim (hn hu.symm)
    rw [no _ h] at hu
    exact h1 b (mem_sdiff.mpr ⟨hb,h⟩) u hu
  obtain ⟨e,he,j,hj⟩ := hi
  have hf : e ∈ L := by
    by_contra hn
    exact old ⟨e,mem_sdiff.mpr ⟨he,hn⟩,j,by rw [← no _ hn]; exact hj⟩
  let l := (pick e hf).choose
  have ha : z e l ∈ a e := by simp only [a,dite_eq_left hf]; exact (pick e hf).choose_spec.2.1
  have hb' := (pick e hf).choose_spec.1
  refine ⟨_,sub _ hf ha,hb',e,he,l,congrFun (yes _ hf) l,?_⟩
  intro f h g hg
  change x f g = z e l at hg
  by_cases h' : f ∈ L
  · rw [yes _ h'] at hg
    exact single e hf f h' g (hg.symm ▸ hb') (hg.symm ▸ ha)
  rw [no _ h'] at hg
  exact False.elim (old ⟨f,mem_sdiff.mpr ⟨h,h'⟩,g,hg.symm ▸ sub _ hf ha⟩)

end
end UE.Repair
