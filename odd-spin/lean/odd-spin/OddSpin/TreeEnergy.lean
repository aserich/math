module
public import OddSpin.EdgeField

@[expose] public section
open MeasureTheory Filter Topology
open OAI.DilutedSpinGlass OAI.DilutedSpinGlass.UniversalDictionary.Flexible
open scoped NNReal
namespace OddSpin.Link
noncomputable section
open OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement
open HeterogeneousMarks PhysicalRoot KernelTower PrescribedTree ConcreteReservoir
attribute [local instance] carrierMeasurable carrierBorel
open Layer OddSpin.Tree Kernel
open OAI.DilutedSpinGlass.UniversalDictionary


/-! # Tracking the two spin weights through the site recursion

A constant shift is recorded once at the leaves. Under a new independent
control, conditional children pair independently at each level, and the
two terminal weights multiply. -/
variable {α β : Type} [Fintype α] [Fintype β] {L k : ℕ}

lemma lawOf_const {X : Type} (P : FiniteLaw α) (x : X) :
    lawOf P (fun _ => x) = Law.point x := by
  refine Law.eq (μ:=lawOf P _) (Law.canon_canon _) (Law.canon_point _) ?_
  intro f; rw [lawOf_avg,Law.point_avg,FiniteLaw.expect_const]

lemma lawOf_prod {X Y Z : Type} (P : FiniteLaw α) (Q : FiniteLaw β) (x : α → X) (y : β → Y)
    (f : X → Y → Z) :
    lawOf (P.bind (fun _ => Q)) (fun w => f (x w.1) (y w.2)) =
      (lawOf P x).bind₂ (lawOf Q y) f := by
  refine Law.eq (μ:=lawOf _ _) (Law.canon_canon _) (Law.canon_bind₂ ..) ?_
  intro g; simp only [lawOf_avg,Law.bind₂_avg,FiniteLaw.expect_bind]

def fits : {l : ℕ} → (m : Fin l → ℝ) → KernelTower α (l+1) →
    (FinitePath α (l+1) → Bool) → (FinitePath α (l+1) → ℝ) → ℝ → Hier (levels m) → Prop
  | 0,_,Z,V,H,c,w => ∀ f : Bool → ℝ,
      Z.1.expect (fun a => Real.exp (H (a,())) * f (V (a,()))) =
      Real.exp c * ((w.up * f true + w.dn * f false)/2)
  | l+1,m,Z,V,H,c,w =>
    ∃ u : α → Hier (levels (fun i : Fin l => m i.succ)),
      (lawOf Z.1 u : Law _) = w ∧
      ∀ a, fits (fun i => m i.succ) (Z.2 a) (fun y => V (a,y)) (fun y => H (a,y)) c (u a)

lemma fits_zero (m : Fin L → ℝ) :
    fits m (emptyTower Bool (L+1)) (Replacement.leaf L) (fun _ => 0) 0 (unit (levels m)) := by
  induction L with
  | zero =>
    intro f
    change coinMean (fun a : Bool => Real.exp 0 * f a) = Real.exp 0 * ((1*f true + 1*f false)/2)
    rw [coin_binary]; simp
  | succ l ih =>
    refine ⟨fun _ => unit (levels (fun i : Fin l => m i.succ)),?_,fun _ => ih _⟩
    exact lawOf_const _ _

lemma fits_pay {Z : KernelTower α (L+1)} {V : FinitePath α (L+1) → Bool}
    {H : FinitePath α (L+1) → ℝ} {c : ℝ} (m : Fin (L+1) → ℝ) (hp : ∀ i, 0 < m i)
    (hl : m (Fin.last L) = 1) {w : Hier (levels (fun i : Fin L => m i.castSucc))}
    (hw : fits (fun i => m i.castSucc) Z V H c w) :
    backwardLog _ Z m H = price (levels (fun i : Fin L => m i.castSucc)) w + c := by
  induction L with
  | zero =>
    have he := hw (fun _ => 1)
    change Z.1.logMean (m 0) (fun a => H (a,())) = Real.log (Kernel.mass w) + c
    simp only [mul_one] at he
    rw [show m 0 = 1 from hl,FiniteLaw.logMean,FiniteLaw.expMoment]
    simp only [one_mul,div_one,he]
    change Real.log (Real.exp c * Kernel.mass w) = _
    erw [Real.log_mul (Real.exp_pos _).ne' (Kernel.mass_pos _).ne',Real.log_exp,add_comm]
  | succ l ih =>
    obtain ⟨u,rfl,h⟩ := hw
    let m' : Fin (l+1) → ℝ := fun i => m i.succ
    let ms := levels (fun i : Fin l => m' i.castSucc)
    have he (a : α) : backwardLog _ (Z.2 a) m' (fun y => H (a,y)) = price ms (u a) + c :=
      ih m' (fun i => hp i.succ) (by exact hl) (h a)
    change Z.1.logMean (m 0) (fun a => backwardLog _ (Z.2 a) m' (fun y => H (a,y))) =
      free (lawOf Z.1 u) (m 0) (price ms) + c
    simp only [he,FiniteLaw.logMean_add _ (hp 0).ne']
    simp only [free,ite_eq_right (hp 0).ne',
      Layer.norm,lawOf_avg,FiniteLaw.logMean,FiniteLaw.expMoment]



variable {αs : Fin k → Type} [∀ i,Fintype (αs i)]

set_option maxHeartbeats 800000 in
lemma fits_feed (b : ℝ) (e : Bool) (a : ∀ i, αs i) (j : Fin (k+1)) (m : Fin L → ℝ)
    {Z : KernelTower α (L+1)} {V : FinitePath α (L+1) → Bool}
    {H : FinitePath α (L+1) → ℝ} {c : ℝ} {w : Hier (levels m)} (hw : fits m Z V H c w)
    (U : (i : Fin k) → KernelTower (αs i) L) (D : (i : Fin k) → FinitePath (αs i) L → ℝ) :
    fits m (KernelTower.prod _ Z (pad a L (KernelTower.pi L U)))
      (fun z => V (pathFst _ z))
      (fun z => H (pathFst _ z) + localCost L D j (signedTable k b e) V z)
      (c + Real.log (Real.cosh b))
      (fuse (levels m) w (Layer.encode (tiltSign_lt b e) _ (partner m U D))) := by
  induction L with
  | zero =>
    intro f
    let r := ∏ i, Real.tanh (D i ())
    let g : Bool → ℝ := fun s => Real.cosh b * (1 + tiltSign b e * spin s * r) * f s
    change (Z.1.bind (fun _ => FiniteLaw.point a)).expect (fun t =>
      Real.exp (H (t.1,()) + lastCost (signedTable k b e) j (V (t.1,())) (fun i => D i ())) *
      f (V (t.1,()))) =
      Real.exp _ * (((w.up*(1+tiltSign b e*pol (polarized r))) * f true +
      w.dn*(1-tiltSign b e*pol (polarized r)) * f false)/2)
    rw [polarized_pol (partner_mean (fun i => D i ())),FiniteLaw.expect_bind,Real.exp_add,
      Real.exp_log (Real.cosh_pos _)]
    simp only [FiniteLaw.expect_const,Real.exp_add,pay_exp,mul_assoc]
    have he := hw g
    simp only [g,r,mul_assoc] at he
    rw [he]
    simp [spin]; ring
  | succ l ih =>
    obtain ⟨u,rfl,h⟩ := hw
    let m' : Fin l → ℝ := fun i => m i.succ
    let ms := levels m'
    let t := fun v => partner m' (knobs U v) (nextD D v)
    let z := fun v => Layer.encode (tiltSign_lt b e) ms (t v)
    refine ⟨fun r => fuse ms (u r.1) (z r.2),?_,fun r =>
      ih m' (h r.1) (knobs U r.2) (nextD D r.2)⟩
    change lawOf (Z.1.bind (fun _ => children U)) (fun r => fuse ms (u r.1) (z r.2)) =
      (lawOf Z.1 u).bind₂ ((lawOf (children U) t).map (Layer.encode (tiltSign_lt b e) ms)) (fuse ms)
    rw [lawOf_prod,map_lawOf]
    rfl


def single (b : ℝ) (q : Message Bool L k) : Hier (grid L) :=
  Layer.encode (tiltSign_lt b q.2) (grid L) (ticket q.1)

def accumulate (b : ℝ) : Hier (grid L) → List (Message Bool L k) → Hier (grid L)
  | w,[] => w
  | w,q::qs => accumulate b (fuse _ w (single b q)) qs

lemma slide (b : ℝ) (w z : Hier (grid L)) (qs : List (Message Bool L k)) :
    accumulate b (fuse _ w z) qs = fuse _ (accumulate b w qs) z := by
  induction qs generalizing w with
  | nil => rfl
  | cons q qs ih =>
    rw [accumulate,accumulate,fuse_comm _ (fuse _ w z),←fuse_assoc,ih,fuse_comm _ (single b q)]

lemma acc_stack (b : ℝ) (S : Point L) (qs : List (Message Bool L k)) (c : ℝ)
    (w : Hier (grid L)) (hw : fits (gridM L) S.T S.V S.H c w) :
    Replacement.value (stack (signedTable k b) S qs) =
      price _ (accumulate b w qs) + (c + qs.length * Real.log (Real.cosh b)) := by
  induction qs generalizing S w c with
  | nil =>
    simp only [stack,accumulate,List.length_nil,Nat.cast_zero,zero_mul,add_zero]
    exact fits_pay _ (gridExponents_pos _) (gridExponents_last _) hw
  | cons q qs ih =>
    have h : fits (gridM L) (feed S (signedTable k b) q).T (feed S (signedTable k b) q).V
        (feed S (signedTable k b) q).H (c+Real.log (Real.cosh b)) (fuse _ w (single b q)) :=
      fits_feed b q.2 (emptyLetter q.1) q.1.1 _ hw (present q.1).U (present q.1).D
    rw [stack,accumulate,ih _ _ _ h,List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

def sumFields (b : ℝ) (qs : List (Message Bool L k)) :=
  accumulate b (unit (grid L)) qs

lemma sumFields_cons (b : ℝ) (q : Message Bool L k) (qs : List (Message Bool L k)) :
    sumFields b (q::qs) = fuse _ (sumFields b qs) (single b q) :=
  slide b _ _ _

lemma star_cost (b : ℝ) (qs : List (Message Bool L k)) :
    star (signedTable k b) qs =
      price _ (sumFields b qs) + qs.length * Real.log (Real.cosh b) := by
  simpa only [zero_add,Replacement.star,sumFields,grid] using acc_stack b (zeroPoint L) qs 0 _ (fits_zero (gridM L))

end
end OddSpin.Link
