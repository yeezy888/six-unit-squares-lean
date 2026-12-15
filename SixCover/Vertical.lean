import SixCover.Incidence
import SixCover.Chords

/-!
The lower gap on a vertical edge in section 6.
Instead of taking limits at the endpoints, we select an interior point of
the gap and two specific points on the right horizontal half-axis.
-/

noncomputable section
namespace SixCover

/-- The three-point bound used for the left edge and the two positive half-axes. -/
theorem left_three_points {C : Square} {t r u : ℝ}
    (hw : C.w < 1) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (hp : C.Contains (-1) (-t)) (hq : C.Contains r 0) (hz : C.Contains 0 u) :
    r+u < 1 := by
  have hc := C.hc
  have hs := C.hs
  have hcs := C.hcs
  have h₁ : C.c*(1+r)+C.s*t < 1 := by linarith only [(Projection.widths hw hq hp).1]
  have h₂ : C.c+C.s*(t+u) < 1 := by linarith only [(Projection.widths hw hz hp).1]
  have h₃ : C.s*(1+r)-C.c*t < 1 := by linarith only [(Projection.widths hw hp hq).2]
  rcases le_total C.s C.c with h|h
  · have hmin : 2 ≤ 2*C.c+C.s := by
      have hsq : (2:ℝ)^2 ≤ (2*C.c+C.s)^2 := by
        linarith only [hcs, mul_le_mul_of_nonneg_right h hs, sq_nonneg C.s]
      exact (sq_le_sq₀ (by norm_num) (by positivity)).mp hsq
    by_contra! hru
    linarith only [hmin, h₁, h₂, mul_le_mul_of_nonneg_right h hr,
      mul_nonneg hs ht, mul_le_mul_of_nonneg_left hru hs]
  · have hm : C.c+C.s ≤ 1+C.c*C.s := by
      have hc' : C.c ≤ 1 := by nlinarith
      have hs' : C.s ≤ 1 := by nlinarith
      linarith only [mul_nonneg (sub_nonneg.mpr hc') (sub_nonneg.mpr hs')]
    have hs' : 0 < C.s := by nlinarith
    by_contra! hru
    have hd : C.c*C.s*r ≤ C.s^2*r := by
      linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hs) hr]
    linarith only [hcs, hm, hd, mul_lt_mul_of_pos_left h₃ hs',
      mul_le_mul_of_nonneg_left h₂.le hc,
      mul_le_mul_of_nonneg_left hru (mul_nonneg hc hs)]

/-- An interior point of the lower left gap cannot share a square with
a point of the bottom edge farther to the right. -/
theorem lower_gap_distance {F : Square} {t d : ℝ} (hw : F.w < 1)
    (ht : 0 ≤ t) (hd : t < d) (hp : F.Contains d (-1)) :
    ¬ F.Contains (-1) (-t) := by
  intro hq
  have h : (1+t)^2 < (1+d)^2 := by
    apply (sq_lt_sq₀ (by linarith) (by linarith)).mpr
    linarith
  linarith only [distance hw hp hq, h, sq_nonneg t]

/-- Local incidence assumptions of the lower-left gap case after the other
three sides have been joined. The gap occupies depths strictly between
e₄ and b. The bottom endpoint and bottom midpoint are both in F. -/
structure VerticalGap (C F : Square) (b d₂ e₂ u₂ d₃ e₃ u₃ d₄ e₄ : ℝ) : Prop where
  smallC : C.w < 1
  smallF : F.w < 1
  excess : 0 ≤ e₄
  chain : d₂ > e₂ ∧ e₂ ≥ d₃ ∧ d₃ > e₃ ∧ e₃ ≥ d₄ ∧ d₄ > e₄
  cost₂ : e₂ + u₂ < d₂
  cost₃ : u₃ < d₃
  size : d₂ ≤ 1
  gap : e₄ < b
  onGap : ∀ t : ℝ, e₄ < t → t < b → C.Contains (-1) (-t) ∨ F.Contains (-1) (-t)
  bottom : F.Contains 0 (-1)
  endpoint : F.Contains d₂ (-1)
  upper : ∀ y : ℝ, 0 < y → y < 1-u₃ → C.Contains 0 y
  right : ∀ x : ℝ, 0 < x → x < 1-u₂ → C.Contains x 0 ∨ F.Contains x 0

/-- The lower left gap forces two parallel chords of F of total length at least 1. -/
theorem vertical_gap (C F : Square) (b d₂ e₂ u₂ d₃ e₃ u₃ d₄ e₄ : ℝ) :
    ¬ VerticalGap C F b d₂ e₂ u₂ d₃ e₃ u₃ d₄ e₄ := by
  intro p
  obtain ⟨h₂, hj₂, h₃, hj₃, h₄⟩ := p.chain
  have he : 0 < e₂ := by linarith only [p.excess, hj₂, h₃, hj₃, h₄]
  have hd : e₄ < d₂ := by linarith only [h₂, hj₂, h₃, hj₃, h₄]
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min p.gap hd)
  have ht0 := p.excess.trans ht.le
  obtain ⟨htb, htd⟩ := lt_min_iff.mp ht'
  have hc : C.Contains (-1) (-t) :=
    (p.onGap t ht htb).resolve_right (lower_gap_distance p.smallF ht0 htd p.endpoint)
  have ht₃ : C.Contains 0 (1-d₃) :=
    p.upper _ (by linarith only [p.size, h₂, hj₂]) (by linarith only [p.cost₃])
  have hf : ∀ x : ℝ, e₂ ≤ x → x < 1-u₂ → F.Contains x 0 := by
    intro x hx hx'
    have hx0 := he.trans_le hx
    rcases p.right x hx0 hx' with h | h
    · linarith only [left_three_points p.smallC ht0 hx0.le hc h ht₃, hx, hj₂]
    · exact h
  have h₁ : F.Contains e₂ (-1+1) := by
    simpa using hf e₂ le_rfl (by linarith only [p.size, p.cost₂])
  have h₂' : F.Contains (1-d₂+e₂) (-1+1) := by
    simpa using hf (1-d₂+e₂) (by linarith only [p.size]) (by linarith only [p.cost₂])
  linarith only [Chords.horizontal p.smallF p.bottom p.endpoint h₁ h₂']

end SixCover
