module

public import Capacity.Probability

/-! Systematic encoding by a binary generator matrix. A pigeonhole
induction finds enough information coordinates even for dependent checks. -/
@[expose] public section
namespace Capacity
open Finset
noncomputable section

abbrev Bits (n : ℕ) := Fin n → B₂

namespace Binary
variable {D S : Type} [Fintype D] [DecidableEq D] [Fintype S] [AddCommGroup S]

def coord (d : D) : (D → B₂) →+ B₂ := AddMonoidHom.mk' (fun x ↦ x d) fun _ _ ↦ rfl

theorem information (m : ℕ) (g : (D → B₂) →+ S)
    (hc : 2^m * Fintype.card S ≤ Fintype.card (D → B₂)) :
    ∃ read : Fin m → D, ∀ b : Bits m, ∃ w, g w = 0 ∧ ∀ j,w (read j) = b j := by
  induction m generalizing S with
  | zero =>
    exact ⟨Fin.elim0,fun _ ↦ ⟨0,map_zero _,fun j ↦ Fin.elim0 j⟩⟩
  | succ m ih =>
    have hlt : Fintype.card S < Fintype.card (D → B₂) := by
      have hh : 1 < 2^(m+1) := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (Nat.succ_ne_zero _)
      exact (lt_mul_of_one_lt_left (Fintype.card_pos (α:=S)) hh).trans_le hc
    obtain ⟨x,y,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt g hlt
    let u := x-y
    have hu : g u = 0 := by simp [u,he]
    obtain ⟨d,hd⟩ := not_forall.mp (mt funext (sub_ne_zero.mpr hne))
    have hd' : u d = 1 :=
      ((by decide : ∀ a : B₂,a = 0 ∨ a = 1) _).resolve_left hd
    have hs : 2^m * Fintype.card (S × B₂) ≤ Fintype.card (D → B₂) := by
      rw [Fintype.card_prod,show Fintype.card B₂ = 2 from Fintype.card_fin _]
      exact le_trans (le_of_eq (by ring : 2^m * (Fintype.card S * 2) =
        2^(m+1) * Fintype.card S)) hc
    obtain ⟨r,hr⟩ := ih (g.prod (coord d)) hs
    refine ⟨Fin.cons d r,fun b ↦ ?_⟩
    let v := if b 0 = 1 then u else 0
    have hv : g v = 0 := by unfold v;split <;> simp [hu]
    have hvd : v d = b 0 := by
      rcases (by decide : ∀ a : B₂,a = 0 ∨ a = 1) (b 0) with h|h <;> simp [v,h,hd']
    obtain ⟨w,hw,hw'⟩ := hr (fun j ↦ b j.succ - v (r j))
    have hg : g w = 0 := congrArg Prod.fst hw
    have hw0 : w d = 0 := congrArg Prod.snd hw
    refine ⟨w+v,by rw [map_add,hv,hg,zero_add],fun j ↦ ?_⟩
    cases j using Fin.cases with
    | zero => simp [hw0,hvd]
    | succ k => simp [hw']

/-- A generator given by m binary columns, with a coordinate left inverse. -/
structure Generator (g : (D → B₂) →+ S) (m : ℕ) where
  read : Fin m → D
  col : Fin m → D → B₂
  null : ∀ j,g (col j) = 0
  pivot : ∀ j k,col j (read k) = if j = k then 1 else 0
  pins : Finset D
  frozen : ∀ j,∀ a ∈ pins,col j a = 0
  unique : ∀ w,g w = 0 → (∀ a ∈ pins,w a = 0) → (∀ j,w (read j) = 0) → w = 0

theorem exists_generator (g : (D → B₂) →+ S) {m : ℕ}
    (hc : 2^m * Fintype.card S ≤ Fintype.card (D → B₂)) :
    Nonempty (Generator g m) := by
  obtain ⟨read,hr⟩ := information m g hc
  classical
  let valid := fun t : Finset D ↦ ∀ b : Bits m,∃ w,g w = 0 ∧
    (∀ k,w (read k) = b k) ∧ ∀ a ∈ t, w a = 0
  let options := univ.filter valid
  have hn : options.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_univ _,fun b ↦ ?_⟩⟩
    obtain ⟨w,hw,he⟩ := hr b
    exact ⟨w,hw,he,by simp⟩
  obtain ⟨t,ht,hm⟩ := exists_max_image options Finset.card hn
  have h := (mem_filter.mp ht).2
  choose v hv hp hz using fun j : Fin m ↦ h fun k ↦ if j = k then 1 else 0
  refine ⟨read,v,hv,hp,t,hz,fun w hw h0 hj ↦ ?_⟩
  by_contra he
  obtain ⟨a,ha⟩ := not_forall.mp (mt funext he)
  have han : a ∉ t := fun ha' ↦ ha (h0 a ha')
  have ha1 : w a = 1 :=
    ((by decide : ∀ z : B₂,z = 0 ∨ z = 1) _).resolve_left ha
  have hx : valid (insert a t) := by
    intro b
    obtain ⟨u,hu,hu',hu0⟩ := h b
    by_cases h1 : u a = 0
    · exact ⟨u,hu,hu',by simpa only [forall_mem_insert] using And.intro h1 hu0⟩
    have hu1 : u a = 1 :=
      ((by decide : ∀ z : B₂,z = 0 ∨ z = 1) _).resolve_left h1
    refine ⟨u-w,by rw [map_sub,hu,hw,sub_zero],fun j ↦ ?_,?_⟩
    · simp [hu',hj]
    rw [forall_mem_insert]
    exact ⟨by simp [hu1,ha1],fun z hz ↦ by simp [hu0 z hz,h0 z hz]⟩
  have hy := hm (insert a t) (mem_filter.mpr ⟨mem_univ _,hx⟩)
  rw [card_insert_of_notMem han] at hy
  omega

namespace Generator
variable {m : ℕ} {g : (D → B₂) →+ S} (E : Generator g m)

def encode (b : Bits m) : D → B₂ :=
  ∑ j, if b j = 1 then E.col j else 0

def recover (x : D → B₂) : Bits m := fun j ↦ x (E.read j)

omit [Fintype S] [DecidableEq D] [Fintype D] in
theorem check (b : Bits m) : g (E.encode b) = 0 := by
  rw [encode,map_sum]
  exact sum_eq_zero fun j _ ↦ by split <;> simp [E.null]

omit [Fintype S] [DecidableEq D] [Fintype D] in
@[simp] theorem correct (b : Bits m) : E.recover (E.encode b) = b := by
  funext k
  rw [recover,encode,Finset.sum_apply]
  rw [sum_eq_single k]
  · rcases (by decide : ∀ a : B₂,a = 0 ∨ a = 1) (b k) with he|he <;> simp [he,E.pivot]
  · intro j _ hj
    split <;> simp [E.pivot,hj]
  simp

omit [Fintype S] [DecidableEq D] [Fintype D] in
theorem freeze (b : Bits m) (a : D) (ha : a ∈ E.pins) : E.encode b a = 0 := by
  rw [encode,Finset.sum_apply]
  apply sum_eq_zero
  intro j _
  split
  · exact E.frozen j a ha
  rfl

omit [Fintype S] [DecidableEq D] [Fintype D] in
theorem exact_range (w : D → B₂) :
    w ∈ Set.range E.encode ↔ g w = 0 ∧ ∀ a ∈ E.pins,w a = 0 := by
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨E.check b,E.freeze b⟩
  rintro ⟨hw,hf⟩
  refine ⟨E.recover w,sub_eq_zero.mp (E.unique _ ?_ ?_ ?_)⟩
  · rw [map_sub,E.check,hw,sub_zero]
  · exact fun a ha ↦ by simp [E.freeze _ a ha,hf a ha]
  intro j
  exact sub_eq_zero.mpr (congrFun (E.correct (E.recover w)) j)

end Generator
end Binary
end
end Capacity

