import SixCover.Rectangle

/-! Section 9.4. Both orientations at small inclination. -/
namespace SixCover
open Interp
set_option maxHeartbeats 900000

private theorem lowerSlope {x : ℝ} (h : 0.3 < x) (h' : x ≤ 0.6) :
    3*x-0.26 < lam x := by
  unfold lam
  rw [lt_div_iff₀ (show 0 < 1-x^2 by nlinarith)]
  linarith only [mul_nonneg (sq_nonneg (x-0.36))
    (show 0 ≤ 3*x+1.9 by linarith),h']

private theorem upperSlope {x : ℝ} (h : 0.6 ≤ x) (h' : x < 5/7) :
    7*x-2.4 < lam x := by
  unfold lam
  rw [lt_div_iff₀ (show 0 < 1-x^2 by nlinarith)]
  linarith only [mul_nonneg (sq_nonneg (x-0.6))
    (show 0 ≤ 7*x+6 by linarith),h']

private theorem midY {x y m l e : ℝ} (p : Params x y m l e)
    (hx : x ≤ 0.41) : 1.18*y ≤ Y x y := by
  have x0 := p.x0
  have y0 := p.y0
  have x1 := p.x1
  have z : 0 < x-y := by linarith [p.xy]
  have a : 0 ≤ 1-2*x-x^2+x^3+x*y*(1-x) := by
    nlinarith only [hx,x0,pow_nonneg x0.le 3,
      mul_nonneg (mul_nonneg x0.le y0.le) (sub_nonneg.mpr x1.le)]
  calc
    _ ≤ 2*(1-x)*y := by nlinarith only [hx,y0]
    _ ≤ Y x y := by
      unfold Y
      rw [le_div_iff₀ (by positivity : 0 < (x-y)*(1+x*y))]
      linarith only [mul_nonneg (sq_nonneg y) a]

private theorem midL {x y m l e : ℝ} (p : Params x y m l e)
    (s : Plus x y m l e ∨ Minus x y m l e) (hx : x ≤ 0.41) (hm : m ≤ 0.56)
    (he : e < 0.1462) : l < x+0.147-(2.16-4*x)*y := by
  have h : l < x+e-(H x-m)*Y x y := by
    rcases s with s | s
    · linarith only [s.p3,mul_nonneg p.m0 p.ylo.le]
    · exact s.n4
  have h0 : 0 < 2*x := by linarith [p.x0]
  have v : (2.16-4*x)*50/59+0.56 < H x := by
    unfold H
    rw [lt_div_iff₀ h0]
    linarith only [sq_nonneg (x-0.41),hx]
  have u := mul_le_mul (show (2.16-4*x)*50/59 ≤ H x-m by linarith)
    (midY p hx) (by linarith [p.y0]) (by linarith)
  linarith only [h,u,he]

private theorem midCost {x y m l e : ℝ} (p : Params x y m l e)
    (hy : y < 0.19) (he : e < 0.1462) : D x y-q l-K y < cost y := by
  have y0 := p.y0
  have k0 : 0 ≤ K y := div_nonneg (sq_nonneg _) (by nlinarith)
  have k1 : K y < 0.039 := by
    unfold K
    rw [div_lt_iff₀ (show 0 < 1-2*y^2 by nlinarith)]
    nlinarith
  have he' : E y < 0.0031 := by
    unfold E
    rw [div_lt_iff₀ (show 0 < 1-K y^2 by nlinarith)]
    nlinarith
  apply lt_min _ p.gap
  apply p.tri.trans
  unfold J
  rw [div_lt_div_iff₀ p.den (show 0 < 0.85-y by linarith)]
  linarith only [he,he']

private theorem impossible {x y m l e A w : ℝ} (p : Params x y m l e)
    (hw : 0 ≤ w) (hA : A < lam x) (hl : l < x+0.147-w*y)
    (h : D x y-q l-K y < cost y) (r : Good x y A w (cost y)) : False := by
  have a : 0 < 2-(x+0.147-w*y) := by linarith [p.x1,mul_nonneg hw p.y0.le]
  have hq : q l < q (x+0.147-w*y) := by
    unfold q
    rw [div_lt_div_iff₀ (show 0 < 2-l by linarith) a]
    linarith only [hl]
  have yn : 0 < N y := by
    have := p.y0
    unfold N
    positivity
  unfold D at h
  unfold Good at r
  linarith only [h,r,hq,mul_lt_mul_of_pos_right hA yn]

theorem exclude_middle {x y m l e : ℝ} (p : Params x y m l e)
    (s : Plus x y m l e ∨ Minus x y m l e) (hx : 0.3 < x) (hx' : x < 5/7)
    (hy : 1/32 < y) (hy' : y < 0.19) (hm : m ≤ 0.56) : False := by
  have he : e < 0.1462 := by nlinarith only [hm,p.m0,p.ee,p.e0]
  have c := midCost p hy' he
  have hl : l < x+0.147-0*y := by linarith only [he,p.chord]
  rcases le_total x 0.41 with t | t
  · exact impossible p (by linarith) (lowerSlope hx (by linarith))
      (midL p s t hm he) c (rect1 hy.le hy'.le hx.le t)
  rcases le_total x 0.6 with u | u
  · exact impossible p le_rfl (lowerSlope hx u) hl c (rect2 hy.le hy'.le t u)
  · exact impossible p le_rfl (upperSlope u hx') hl c (rect3 hy.le hy'.le u hx'.le)
end SixCover
