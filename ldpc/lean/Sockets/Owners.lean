module
public import Sockets.Variation

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} {n k m d N j l : ℕ} {a b C c t δ ε : ℝ}
  {tag : Fin k → Y} {i u : Fin k} {r z : Fin n} {D E : Fin k → Rate Q}
variable [Fintype S] {M : Model S Q k} {A A' : Sheet Q k n} {e σ τ : Design n tag}
  {K L : Rate (Config S n)} {p : Dist S} {q : Dist (Config S n)}
variable {I : Type} [Fintype I] [DecidableEq I] {ρ : Trial (Config S n)}
  {J : Type} [Fintype J] [DecidableEq J] {T : I → Dist (Wire n k)}

def indexGap (q : Dist (Config S n)) (w : I → Fin n) :=
  diff (q.image fun z => z ∘ w) (joint (marg q ∘ w))

theorem indexGap_ct (w : I → Fin n) : Continuous fun q : Dist (Config S n) => indexGap q w :=
  diff_ct.comp ((Dist.image_ct _).prodMk (joint_ct.comp
    (continuous_pi fun i => marg_ct (w i))))

theorem indexGap_reindex (q : Dist (Config S n)) (w : I → Fin n) (e : I ≃ J) :
    indexGap q w = indexGap q (w ∘ e.symm) := by
  have he {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
      (u : A → Fin n) (v : A ≃ B) :
      indexGap q (u ∘ v.symm) ≤ indexGap q u := by
    have hh := diff_image (q.image fun z => z ∘ u) (joint (marg q ∘ u))
      (fun z => z ∘ v.symm)
    rw [joint_change,Dist.image_comp] at hh
    exact hh
  have hh := he (w ∘ e.symm) e.symm
  rw [Equiv.symm_symm,Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] at hh
  exact le_antisymm hh (he w e)

variable [Fintype Q]

def select (M : Model S Q k) (w : I → Wire n k) (z : Config S n) (i : I) := wire M (w i) z
def collect (M : Model S Q k) (q : Dist (Config S n)) (w : I → Wire n k) :=
  q.image (select M w)
def splitLaw (M : Model S Q k) (q : Dist (Config S n)) (w : I → Wire n k) :=
  joint (cell M q ∘ w)
def depart (M : Model S Q k) (w : I → Wire n k) (q : Dist (Config S n)) :=
  diff (collect M q w) (splitLaw M q w)

theorem depart_ct (M : Model S Q k) (w : I → Wire n k) : Continuous (depart M w) :=
  diff_ct.comp ((Dist.image_ct _).prodMk (joint_ct.comp (continuous_pi fun _ => cell_ct' _ _)))

theorem depart_owner (M : Model S Q k) (q : Dist (Config S n)) (w : I → Wire n k) :
    depart M w q ≤ indexGap q (Prod.fst ∘ w) := by
  let v (i) := M.port (w i).2
  have hh := diff_image (q.image fun z => z ∘ Prod.fst ∘ w)
    (joint (marg q ∘ Prod.fst ∘ w)) (fun z i => v i (z i))
  rw [Dist.image_comp,joint_transform] at hh
  unfold depart splitLaw
  have he : cell M q ∘ w = fun i => (marg q (w i).1).image (v i) :=
    funext fun _ => cell_marg _ _ _
  rw [he]
  exact hh

variable [NeZero n]

omit [Fintype Q] in
theorem iid_uniform (n d : ℕ) [NeZero n] : iid (uni n) d = tuples n d := by
  apply Dist.ext_E
  intro f
  exact (batch_finite (uni n) d f).symm.trans (batch_uniform _ _)

omit [Fintype Q] in
theorem iid_factor (h : WeakDep ρ δ) (I : Type) [Fintype I] [DecidableEq I] :
    (joint (fun _ : I => uni n)).E (fun w => av ρ fun q => indexGap q w) ≤
      factorError S (Fintype.card I) δ := by
  let e := Fintype.equivFin I
  let G (w : Fin (Fintype.card I) → Fin n) := av ρ (jointErr w)
  have he (w : I → Fin n) : av ρ (fun q => indexGap q w) = G (w ∘ e.symm) :=
    congrArg (av ρ) (funext fun q => indexGap_reindex q w e)
  simp only [he]
  rw [← Dist.image_E _ (fun z => z ∘ e.symm) G,joint_change]
  change (iid (uni n) (Fintype.card I)).E G ≤ _
  rw [iid_uniform]
  exact h.factor _

omit [Fintype Q] in
theorem bounded_factor (h : WeakDep ρ δ) {U : I → Dist (Fin n)} (ha : 0 ≤ a)
    (hu : ∀ i x, U i x ≤ a * uni n x) :
    (joint U).E (fun w => av ρ fun q => indexGap q w) ≤
      a^Fintype.card I * factorError S (Fintype.card I) δ := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (iid_factor h I) (pow_nonneg ha _))
  rw [Dist.E,Dist.E,mul_sum]
  exact sum_le_sum fun w _ => by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (joint_bound ha hu w)
      ((av_mean ρ).pos (indexGap_ct w) fun _ _ => diff_nn _ _)

theorem port_factor (h : WeakDep ρ δ) (M : Model S Q k) (ha : 0 ≤ a)
    (ht : ∀ i x, (T i).image Prod.fst x ≤ a * uni n x) :
    (joint T).E (fun w => av ρ (depart M w)) ≤
      a^Fintype.card I * factorError S (Fintype.card I) δ := by
  have he := bounded_factor h ha ht
  rw [← joint_transform T (fun _ => Prod.fst),Dist.image_E] at he
  exact le_trans ((joint T).mono fun w => av_mono ρ (depart_ct M w)
    (indexGap_ct (Prod.fst ∘ w)) fun q => depart_owner M q w) he
end
end Sockets

