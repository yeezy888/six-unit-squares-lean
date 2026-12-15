import SixCover.Projection

/-!
Squares, covers and the change of scale used in the upper bound.
A separate construction attains target side length two with six unit squares.
-/

noncomputable section
namespace SixCover

/-- A closed square in the plane, represented by a pair of orthogonal unit axes
and the left endpoints of its two projection intervals. -/
structure Square where
  c : ℝ
  s : ℝ
  a : ℝ
  b : ℝ
  w : ℝ
  hc : 0 ≤ c
  hs : 0 ≤ s
  hcs : c^2+s^2 = 1
  hw : 0 < w

def Square.Contains (Q : Square) (u v : ℝ) : Prop :=
  Inside Q.c Q.s Q.a Q.b Q.w u v

/-- The target has half-side length r. The tiles may overlap or extend beyond it. -/
def Covers (r : ℝ) (Q : Fin 6 → Square) : Prop :=
  ∀ u v : ℝ, -r ≤ u → u ≤ r → -r ≤ v → v ≤ r → ∃ i, (Q i).Contains u v

/-- Divide all lengths by a positive scale d while preserving orientation. -/
def Square.shrink (Q : Square) (d : ℝ) (hd : 0 < d) : Square where
  c := Q.c
  s := Q.s
  a := Q.a / d
  b := Q.b / d
  w := Q.w / d
  hc := Q.hc
  hs := Q.hs
  hcs := Q.hcs
  hw := div_pos Q.hw hd

lemma Square.shrink_contains (Q : Square) {d u v : ℝ} (hd : 0 < d)
    (h : Q.Contains (u*d) (v*d)) : (Q.shrink d hd).Contains u v := by
  unfold Square.Contains Inside at h
  change Inside Q.c Q.s (Q.a/d) (Q.b/d) (Q.w/d) u v
  unfold Inside
  obtain ⟨ha, ha', hb, hb'⟩ := h
  refine ⟨(div_le_iff₀ hd).mpr ?_, ?_, (div_le_iff₀ hd).mpr ?_, ?_⟩
  · linarith only [ha]
  · rw [← add_div]
    exact (le_div_iff₀ hd).mpr (by linarith only [ha'])
  · linarith only [hb]
  · rw [← add_div]
    exact (le_div_iff₀ hd).mpr (by linarith only [hb'])

/-- A unit-square cover of a target of side L > 2 produces a cover of [-1,1]²
by squares each of side strictly below one. -/
theorem scale {L : ℝ} (hL : 2 < L) (Q : Fin 6 → Square) (hw : ∀ i, (Q i).w = 1)
    (hc : Covers (L/2) Q) :
    ∃ P : Fin 6 → Square, (∀ i, (P i).w < 1) ∧ Covers 1 P := by
  have hd : 0 < L/2 := by linarith
  refine ⟨fun i => (Q i).shrink (L/2) hd, ?_, ?_⟩
  · intro i
    change (Q i).w / (L/2) < 1
    rw [hw i]
    exact (div_lt_one hd).mpr (by linarith)
  · intro u v hu hu' hv hv'
    have h₁ : -(L/2) ≤ u*(L/2) := by
      linarith only [mul_le_mul_of_nonneg_right hu hd.le]
    have h₂ : u*(L/2) ≤ L/2 := by
      linarith only [mul_le_mul_of_nonneg_right hu' hd.le]
    have h₃ : -(L/2) ≤ v*(L/2) := by
      linarith only [mul_le_mul_of_nonneg_right hv hd.le]
    have h₄ : v*(L/2) ≤ L/2 := by
      linarith only [mul_le_mul_of_nonneg_right hv' hd.le]
    obtain ⟨i, hi⟩ := hc (u*(L/2)) (v*(L/2)) h₁ h₂ h₃ h₄
    exact ⟨i, (Q i).shrink_contains hd hi⟩

/-- Axis-aligned closed unit square with lower left corner (a,b). -/
def Square.unitAt (a b : ℝ) : Square where
  c := 1
  s := 0
  a := a
  b := b
  w := 1
  hc := by norm_num
  hs := le_rfl
  hcs := by norm_num
  hw := by norm_num

lemma Square.unit_contains {a b u v : ℝ} (h₁ : a ≤ u) (h₂ : u ≤ a+1)
    (h₃ : b ≤ v) (h₄ : v ≤ b+1) : (Square.unitAt a b).Contains u v := by
  simpa [Square.Contains, Square.unitAt, Inside] using And.intro h₁ ⟨h₂, h₃, h₄⟩

/-- Two rows with three overlapping horizontal intervals of length one each.
All six unit squares are distinct. -/
def rowCover (i : Fin 6) : Square :=
  Square.unitAt
    (if i.val % 3 = 0 then -1 else if i.val % 3 = 1 then -(1/2) else 0)
    (if i.val < 3 then -1 else 0)

/-- The first and last squares in each row already cover the whole target. -/
theorem attainable : ∃ Q : Fin 6 → Square, (∀ i, (Q i).w = 1) ∧ Covers (2/2) Q := by
  refine ⟨rowCover, fun _ => rfl, ?_⟩
  intro u v hu hu' hv hv'
  rcases le_total u 0 with h | h <;> rcases le_total v 0 with k | k
  · refine ⟨0, ?_⟩
    change (Square.unitAt (-1) (-1)).Contains u v
    apply Square.unit_contains <;> linarith
  · refine ⟨3, ?_⟩
    change (Square.unitAt (-1) 0).Contains u v
    apply Square.unit_contains <;> linarith
  · refine ⟨2, ?_⟩
    change (Square.unitAt 0 (-1)).Contains u v
    apply Square.unit_contains <;> linarith
  · refine ⟨5, ?_⟩
    change (Square.unitAt 0 0).Contains u v
    apply Square.unit_contains <;> linarith

end SixCover
