module

public import MultiView.Score

@[expose] public section

/-!
A direct dual construction for three views. Each observation receives a price.
The inequalities below pay for every possible agreement pattern of a triple,
including fractional covers that do not decompose into integral matchings.
-/

namespace MultiView

/-- The slice of a rectangular box with prescribed coordinate sum is nonempty. -/
theorem box_sum (a b c A B C s : ℝ)
    (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C)
    (lo : a+b+c ≤ s) (hi : s ≤ A+B+C) :
    ∃ x y z : ℝ, a ≤ x ∧ x ≤ A ∧ b ≤ y ∧ y ≤ B ∧ c ≤ z ∧ z ≤ C ∧ x+y+z = s := by
  let x := max a (s-B-C)
  let y := max b (s-x-C)
  have hx : a ≤ x := le_max_left _ _
  have hx' : s-B-C ≤ x := le_max_right _ _
  have hxu : x ≤ A := max_le ha (by linarith)
  have hxv : x ≤ s-b-c := max_le (by linarith) (by linarith)
  have hy : b ≤ y := le_max_left _ _
  have hy' : s-x-C ≤ y := le_max_right _ _
  have hyu : y ≤ B := max_le hb (by linarith)
  have hyv : y ≤ s-x-c := max_le (by linarith) (by linarith)
  exact ⟨x, y, s-x-y, hx, hxu, hy, hyu, by linarith, by linarith, by ring⟩

/-- p, q and r bound incoming anchored triples of types 1, 12 and 13.
    The three unanchored types 2, 3 and 23 can use the maxima of compatible
    anchored types. The 23-to-12 link shares one row but no false pair. -/
structure Prices (a b d c δ p q r x y z : ℝ) : Prop where
  one : p ≤ x
  two : c - max p r ≤ y
  three : c - max p q ≤ z
  twelve : a + q ≤ x + y
  thirteen : b + r ≤ x + z
  twentythree : d + c - max p q ≤ y + z
  total : x+y+z = a+b+d-δ

theorem prices_exist {a b d c δ p q r : ℝ} (loss : Losses a b d c δ)
    (margin : 0 ≤ δ) (hp : 0 ≤ p) (hr : r ≤ c) :
    ∃ x y z, Prices a b d c δ p q r x y z := by
  obtain ⟨hab, hac, hbc, ht⟩ := loss
  have hpq : p ≤ max p q := le_max_left _ _
  have hpr : p ≤ max p r := le_max_left _ _
  have hq : q ≤ max p q := le_max_right _ _
  have hr' : r ≤ max p r := le_max_right _ _
  let s := a+b+d-δ
  obtain ⟨x, y, z, hx, hx', hy, hy', hz, hz', h⟩ :=
    box_sum p (c-max p r) (c-max p q)
      (s-(d+c-max p q)) (s-(b+r)) (s-(a+q)) s
      (by dsimp [s]; linarith) (by dsimp [s]; linarith) (by dsimp [s]; linarith)
      (by dsimp [s]; linarith) (by dsimp [s]; linarith)
  exact ⟨x, y, z, hx, hy, hz, by linarith, by linarith, by linarith, h⟩

end MultiView
