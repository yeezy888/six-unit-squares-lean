import SixCover.Basic

/-!
Projection bounds for the two orientations of the square in the five-point lemma.
All coordinates are ordinary real pairs. The two affine strips have the same width.
-/

noncomputable section
namespace SixCover

/-- Membership of (u,v) in a square given by two orthogonal strip inequalities. -/
def Inside (c s a b w u v : ℝ) : Prop :=
  a ≤ c*u+s*v ∧ c*u+s*v ≤ a+w ∧ b ≤ -s*u+c*v ∧ -s*u+c*v ≤ b+w

/-- Horizontal coordinate of the intersection in the five-point lemma. -/
def X (x y : ℝ) : ℝ := 1-x + H x * Y x y

namespace Projection

variable {c s a b w : ℝ}

/-- The directed differences of the projections of two points are below one. -/
lemma widths {u v r t : ℝ} (hw : w < 1) (hp : Inside c s a b w u v)
    (hq : Inside c s a b w r t) :
    c*u+s*v - (c*r+s*t) < 1 ∧ -s*u+c*v - (-s*r+c*t) < 1 := by
  constructor
  · linarith only [hp.2.1, hq.1, hw]
  · linarith only [hp.2.2.2, hq.2.2.1, hw]

/-- Twice the area is bounded by the product of the two strip widths.
The first point has the smallest first projection. -/
lemma determinant {ua va ub vb ut vt : ℝ}
    (hab : ua ≤ ub) (hat : ua ≤ ut) (hb : ub-ua < 1) (ht : ut-ua < 1)
    (h₁ : vt-va < 1) (h₂ : vt-vb < 1) (h₃ : va-vb < 1) :
    (ub-ua)*(vt-va)-(ut-ua)*(vb-va) < 1 := by
  rcases le_total ut ub with h | h
  · have ht₁ := mul_le_mul_of_nonneg_left h₁.le (sub_nonneg.mpr h)
    have ht₂ := mul_le_mul_of_nonneg_left h₂.le (sub_nonneg.mpr hat)
    linarith only [hb, ht₁, ht₂]
  · have ht₁ := mul_le_mul_of_nonneg_left h₂.le (sub_nonneg.mpr hab)
    have ht₂ := mul_le_mul_of_nonneg_left h₃.le (sub_nonneg.mpr h)
    linarith only [ht, ht₁, ht₂]

lemma area {x y l : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) (hcs : c^2+s^2 = 1)
    (hw : w < 1) (hx : x < 1) (hy : y < 1) (hl : 0 < l)
    (hA : Inside c s a b w (-l) 0) (hB : Inside c s a b w (1-x) 0)
    (hT : Inside c s a b w 0 (1-y)) :
    (l+1-x)*(1-y) < 1 := by
  have hba := widths hw hB hA
  have hta := widths hw hT hA
  have hab : c*(-l)+s*0 ≤ c*(1-x)+s*0 := by
    linarith only [mul_nonneg hc hl.le, mul_nonneg hc (sub_nonneg.mpr hx.le)]
  have hat : c*(-l)+s*0 ≤ c*0+s*(1-y) := by
    linarith only [mul_nonneg hc hl.le, mul_nonneg hs (sub_nonneg.mpr hy.le)]
  have hdet := determinant hab hat hba.1 hta.1 hta.2
    (widths hw hT hB).2 (widths hw hA hB).2
  linarith only [hdet, congrArg (fun t : ℝ => t*((l+1-x)*(1-y))) hcs]

lemma diameter {x y l : ℝ} (hcs : c^2+s^2 = 1) (hw : w < 1)
    (hylo : 0 < Y x y) (hA : Inside c s a b w (-l) 0)
    (hZ : Inside c s a b w (X x y) (Y x y)) :
    l < x + 0.415 - H x * Y x y := by
  have haz := widths hw hA hZ
  have hza := widths hw hZ hA
  have ht {u v : ℝ} (h : u-v < 1) (h' : v-u < 1) : (u-v)^2 < 1 := by
    linarith only [mul_pos (sub_pos.mpr h) (sub_pos.mpr h')]
  have hu := ht hza.1 haz.1
  have hv := ht hza.2 haz.2
  have hd : (X x y + l)^2 < 2 := by
    linarith only [hu, hv, pow_pos hylo 2,
      congrArg (fun t : ℝ => t*((X x y+l)^2+(Y x y)^2)) hcs]
  have hs : X x y + l < 1.415 := by
    nlinarith only [hd, sq_nonneg (X x y + l - 1.415)]
  unfold X at hs
  linarith only [hs]

/-- Normalized projection bounds for a nonnegative slope not exceeding one. -/
lemma normalize {u v m e : ℝ} (hc : 0 < c) (hm : m = s/c) (he : e = 1/c-1)
    (hp : c*u+s*v < 1) : u + m*v < 1+e := by
  have hs : m*c = s := (eq_div_iff hc.ne').mp hm
  have ha : (1+e)*c = 1 := by
    rw [he]
    have h := div_mul_cancel₀ (1:ℝ) hc.ne'
    linarith only [h]
  apply (mul_lt_mul_iff_left₀ hc).mp
  linarith only [hp, ha, congrArg (fun t : ℝ => t*v) hs]

lemma orientation_plus {x y l m e : ℝ} (hc : 0 < c) (hsc : s ≤ c) (hw : w < 1)
    (hyx : y < x) (hm : m = s/c) (he : e = 1/c-1)
    (hA : Inside c s a b w (-l) 0) (hB : Inside c s a b w (1-x) 0)
    (hT : Inside c s a b w 0 (1-y)) (hZ : Inside c s a b w (X x y) (Y x y)) :
    l < x + e ∧ 1-x + m*(1-y) < 1+e ∧ Plus x y m l e := by
  have h₁ : 1-y + m*(1-x) < 1+e := by
    apply normalize hc hm he
    linarith only [(widths hw hT hB).2]
  have h₂ : l + m*(1-y) < 1+e := by
    apply normalize hc hm he
    linarith only [(widths hw hT hA).1]
  have h₃ : X x y+l + m*Y x y < 1+e := by
    apply normalize hc hm he
    linarith only [(widths hw hZ hA).1]
  have hch : l+1-x+m*0 < 1+e := by
    apply normalize hc hm he
    linarith only [(widths hw hB hA).1]
  have hm' : m ≤ 1 := by
    rw [hm]
    exact (div_le_iff₀ hc).mpr (by linarith only [hsc])
  refine ⟨by linarith only [hch], ?_, h₁, h₂, ?_⟩
  · linarith only [h₁, mul_nonneg (sub_nonneg.mpr hm') (sub_nonneg.mpr hyx.le)]
  · unfold X at h₃
    linarith only [h₃]

lemma orientation_minus {x y l m e : ℝ} (hs : 0 < s) (hcs : c ≤ s) (hw : w < 1)
    (hm : m = c/s) (he : e = 1/s-1)
    (hA : Inside c s a b w (-l) 0) (hB : Inside c s a b w (1-x) 0)
    (hT : Inside c s a b w 0 (1-y)) (hZ : Inside c s a b w (X x y) (Y x y)) :
    l < x + e ∧ 1-x + m*(1-y) < 1+e ∧
      (l < 1-y → l + m*(1-y) < 1+e) ∧ Minus x y m l e := by
  have hch : l+1-x+m*0 < 1+e := by
    apply normalize hs hm he
    linarith only [(widths hw hA hB).2]
  have hd : 1-x + m*(1-y) < 1+e := by
    apply normalize hs hm he
    linarith only [(widths hw hT hB).2]
  have ht : 1-y + m*l < 1+e := by
    apply normalize hs hm he
    linarith only [(widths hw hT hA).1]
  have h₁ : X x y + m*(1-y-Y x y) < 1+e := by
    apply normalize hs hm he
    linarith only [(widths hw hT hZ).2]
  have h₃ : Y x y + m*(l+X x y) < 1+e := by
    apply normalize hs hm he
    linarith only [(widths hw hZ hA).1]
  have h₄ : X x y+l + m*(-Y x y) < 1+e := by
    apply normalize hs hm he
    linarith only [(widths hw hA hZ).2]
  have hm' : m ≤ 1 := by
    rw [hm]
    exact (div_le_iff₀ hs).mpr (by linarith only [hcs])
  unfold X at h₁ h₃ h₄
  refine ⟨by linarith only [hch], hd, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    linarith only [ht, mul_nonneg (sub_nonneg.mpr hm') (sub_nonneg.mpr h.le)]
  · linarith only [h₁]
  · linarith only [ht]
  · linarith only [h₃]
  · linarith only [h₄]

end Projection

/-- Necessary projection, triangle and diameter inequalities of the five-point lemma. -/
theorem projection {x y c s a b w l m e : ℝ}
    (hc : 0 ≤ c) (hs : 0 ≤ s) (hcs : c^2+s^2=1) (hw : w < 1)
    (hx : x < 1) (hy : y < 1) (hyx : y < x) (hl : 0 < l) (hylo : 0 < Y x y)
    (hM : m = min c s / max c s) (hE : e = 1 / max c s - 1)
    (hA : Inside c s a b w (-l) 0) (hB : Inside c s a b w (1-x) 0)
    (hT : Inside c s a b w 0 (1-y)) (hZ : Inside c s a b w (X x y) (Y x y)) :
    (l < x + e) ∧ (l+1-x)*(1-y) < 1 ∧ (1-x + m*(1-y) < 1+e) ∧
      (l < 1-y → l + m*(1-y) < 1+e) ∧ (l < x + 0.415 - H x * Y x y) ∧
      (Plus x y m l e ∨ Minus x y m l e) := by
  have harea := Projection.area hc hs hcs hw hx hy hl hA hB hT
  have hdiam := Projection.diameter hcs hw hylo hA hZ
  rcases le_total s c with h | h
  · have hc' : 0 < c := by nlinarith
    rw [min_eq_right h, max_eq_left h] at hM
    rw [max_eq_left h] at hE
    obtain ⟨hch, hd, hp⟩ := Projection.orientation_plus hc' h hw hyx hM hE hA hB hT hZ
    exact ⟨hch, harea, hd, fun _ => hp.p2, hdiam, Or.inl hp⟩
  · have hs' : 0 < s := by nlinarith
    rw [min_eq_left h, max_eq_right h] at hM
    rw [max_eq_right h] at hE
    obtain ⟨hch, hd, ht, hn⟩ := Projection.orientation_minus hs' h hw hM hE hA hB hT hZ
    exact ⟨hch, harea, hd, ht, hdiam, Or.inr hn⟩

end SixCover
