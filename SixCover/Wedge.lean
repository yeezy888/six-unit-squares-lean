import SixCover.Incidence
import SixCover.Corner

/-!
The support tests shared by the two configurations in section 8.
Every square is expressed in the same global coordinates. At the
lower right the local coordinates are (1+v,1-u), and at the upper
right they are (1-u,1-v). The corresponding tests are directed
differences on the second global projection axis.
-/

noncomputable section
namespace SixCover

/-- A named family of six actual squares covering the normalized target.
D need only be a known length along the top edge of the upper right corner.
The corner indices follow the counterclockwise order of the vertices. -/
structure Wedge (C : Square) (a h Δ : ℝ) where
  Q₁ : Square
  Q₂ : Square
  Q₃ : Square
  Q₄ : Square
  F : Square
  D : ℝ
  small₁ : Q₁.w < 1
  small₂ : Q₂.w < 1
  small₃ : Q₃.w < 1
  small₄ : Q₄.w < 1
  smallF : F.w < 1
  smallC : C.w < 1
  leftBottom : Q₁.Contains (-1) (-1)
  leftTop : Q₄.Contains (-1) 1
  rightBottom : Q₂.Contains 1 (-1)
  rightTop : Q₃.Contains 1 1
  edge : Q₃.Contains (1-D) 1
  length : 1-Δ ≤ D
  lowerAngle : a = Q₂.s/(1+Q₂.c)
  upperAngle : h = Q₃.s/(1+Q₃.c)
  lowerLt : a < 1
  upperLt : h < 1
  below : ∀ u v : ℝ, F.Contains u v → v < 0
  cover : ∀ u v : ℝ, -1 ≤ u → u ≤ 1 → -1 ≤ v → v ≤ 1 →
    Q₁.Contains u v ∨ Q₂.Contains u v ∨ Q₃.Contains u v ∨ Q₄.Contains u v ∨
    F.Contains u v ∨ C.Contains u v

namespace Wedge

variable {Q : Square} {u v a h D Δ : ℝ}

lemma cos_pos (ha : a = Q.s/(1+Q.c)) (ht : a < 1) : 0 < Q.c := by
  by_contra! h
  have hz : Q.c = 0 := le_antisymm h Q.hc
  have hs : Q.s = 1 := by nlinarith only [Q.hcs, hz, Q.hs]
  rw [ha, hz, hs] at ht
  norm_num at ht

lemma slope (hc : 0 < Q.c) (ha : a = Q.s/(1+Q.c)) :
    Q.s*a = 1-Q.c ∧ Q.c*lam a = Q.s := by
  have hd : 0 < 1+Q.c := by positivity
  have hs : a*(1+Q.c) = Q.s := (eq_div_iff hd.ne').mp ha
  have hk : Q.s*a = 1-Q.c := by
    apply mul_right_cancel₀ hd.ne'
    linarith only [Q.hcs, congrArg (fun t : ℝ => Q.s*t) hs]
  have hu : Q.s < 1+Q.c := by
    nlinarith only [Q.hcs, hc, sq_nonneg (Q.s-1)]
  have ht : a < 1 := by rw [ha]; exact (div_lt_one hd).mpr hu
  have hn : 0 ≤ a := by rw [ha]; exact div_nonneg Q.hs hd.le
  have hd' : 0 < 1-a^2 := by nlinarith
  refine ⟨hk, ?_⟩
  unfold lam
  rw [← mul_div_assoc]
  apply (div_eq_iff hd'.ne').mpr
  linarith only [hs, congrArg (fun t : ℝ => a*t) hk]

/-- The right bottom corner lies strictly below its supporting line. -/
lemma lower (hw : Q.w < 1) (ho : Q.Contains 1 (-1)) (ha : a = Q.s/(1+Q.c))
    (hv : 0 < v) (hp : Q.Contains u v) :
    v < lam a*(u-1+a) := by
  have hc : 0 < Q.c := by
    by_contra! ht
    have hz : Q.c = 0 := le_antisymm ht Q.hc
    have hs : Q.s = 1 := by nlinarith only [Q.hcs, hz, Q.hs]
    have h := (Projection.widths hw hp ho).1
    rw [hz, hs] at h
    linarith
  obtain ⟨h₁,h₂⟩ := slope hc ha
  apply (mul_lt_mul_iff_right₀ hc).mp
  rw [← mul_assoc, h₂]
  linarith only [(Projection.widths hw hp ho).2, h₁]

/-- The right top corner lies strictly above the shifted supporting line. -/
lemma upper (hw : Q.w < 1) (he : Q.Contains (1-D) 1) (hd : 1-Δ ≤ D)
    (hh : h = Q.s/(1+Q.c)) (ht : h < 1) (hp : Q.Contains u v) :
    lam h*(u-h-Δ) < v := by
  have hc := cos_pos hh ht
  obtain ⟨h₁,h₂⟩ := slope hc hh
  apply (mul_lt_mul_iff_right₀ hc).mp
  rw [← mul_assoc, h₂]
  linarith only [(Projection.widths hw he hp).2, h₁, mul_le_mul_of_nonneg_left hd Q.hs]

end Wedge

/-- On the open wedge, the two left corners are too far away and the bottom
square stays below the axis. The right corner projections give the two tests. -/
theorem wedge_cover {C : Square} {a h Δ : ℝ} (p : Wedge C a h Δ) :
    ∀ u v : ℝ, 0 < v → v < u → u < 1 →
      v < lam a*(u-1+a) ∨ lam h*(u-h-Δ) < v ∨ C.Contains u v := by
  intro u v hv hvu hu
  rcases p.cover u v (by linarith) hu.le (by linarith) (by linarith) with h₁|h₂|h₃|h₄|hF|hC
  · linarith only [distance p.small₁ h₁ p.leftBottom, sq_nonneg u, sq_nonneg v, hv, hvu]
  · exact Or.inl (Wedge.lower p.small₂ p.rightBottom p.lowerAngle hv h₂)
  · exact Or.inr (Or.inl (Wedge.upper p.small₃ p.edge p.length p.upperAngle p.upperLt h₃))
  · linarith only [distance p.small₄ h₄ p.leftTop, sq_nonneg u, sq_nonneg v, hvu]
  · exact (hv.not_gt (p.below u v hF)).elim
  · exact Or.inr (Or.inr hC)

/-- In the reflected case the top corner reaches the midpoint, so Δ = 0 suffices. -/
theorem wedge_cover_zero {C : Square} {a h : ℝ} (p : Wedge C a h 0) :
    ∀ u v : ℝ, 0 < v → v < u → u < 1 →
      v < lam a*(u-1+a) ∨ lam h*(u-h) < v ∨ C.Contains u v := by
  simpa only [sub_zero] using wedge_cover p

end SixCover
