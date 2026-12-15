import SixCover.Basic

/-! Section 9.1. Excluding the small horizontal parameter by scalar inequalities. -/
namespace SixCover
set_option maxHeartbeats 800000


theorem small_x {x y m l e : ℝ} (p : Params x y m l e) (hx : x ≤ 3/10) : False := by
  have x0 := p.x0
  have y0 := p.y0
  have m0 := p.m0
  have h1 : y ≤ 50/41*x^2 := by
    nlinarith only [p.cap1, mul_nonneg y0.le (show 0 ≤ 0.09 - x^2 by nlinarith)]
  have h2 : y ≤ 15/41*x := by nlinarith only [h1, x0, hx]
  have y1 : y < 0.11 := by linarith
  have hx1 : m * (0.89 - m/2) < x := by
    nlinarith only [p.diag, p.el, mul_nonneg m0 (sub_nonneg.mpr y1.le)]
  have m1 : m < 0.46 := by
    by_contra! h
    nlinarith only [hx, hx1, h, p.m1]
  have hm : m < 50/33*x := by nlinarith only [hx1,m1,m0]
  have he : e < 0.345*x := by
    have he' : e < 1.15*x^2 := by nlinarith only [p.el,hm,m0]
    nlinarith only [he',hx,x0]
  have k0 : 0 ≤ K y := div_nonneg (sq_nonneg _) (by nlinarith)
  have ky : K y < 0.113*y := by
    unfold K
    apply (div_lt_iff₀ (by nlinarith : 0 < 1 - 2*y^2)).2
    have : y < 0.113*(1-2*y^2) := by nlinarith
    nlinarith only [mul_lt_mul_of_pos_left this y0]
  have ke : E y < 0.005*y := by
    have kl : K y < 0.013 := by linarith
    have t : (K y)^2 < 0.013*(0.113*y) :=
      by rw [sq]; exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos kl.le ky k0 (by norm_num)
    unfold E
    apply (div_lt_iff₀ (by nlinarith only [k0,kl] : 0 < 1-K y ^ 2)).2
    nlinarith only [t, y0, mul_lt_mul_of_pos_left
      (show 0.99 < 1 - K y ^ 2 by nlinarith only [k0,kl]) y0]
  have kl : K y < 0.042*x := by linarith
  have ql : q l < 0.845*x := by
    have hl : l < 1.345*x := by linarith [p.chord]
    unfold q
    apply (div_lt_iff₀ (by linarith [p.l1] : 0 < 2-l)).2
    nlinarith only [hl,x0,mul_lt_mul_of_pos_left
      (show l < 0.404 by linarith only [hl,hx]) x0]
  have n1 : 1.538*x < N x := by
    unfold N
    rw [lt_div_iff₀ (by linarith : 0 < 1+x)]
    nlinarith
  have n2 : 1.8*y < N y := by
    unfold N
    rw [lt_div_iff₀ (by linarith : 0 < 1+y)]
    nlinarith
  have la : 2*x ≤ lam x := by
    unfold lam
    rw [le_div_iff₀ (by nlinarith : 0 < 1-x^2)]
    nlinarith [mul_nonneg x0.le (sq_nonneg x)]
  have dn : 0.65*x + 3.6*x*y < D x y - q l - K y := by
    unfold D
    nlinarith only [n1,ql,kl,x0,mul_lt_mul_of_le_of_lt_of_nonneg_of_pos la n2
      (by positivity : 0 ≤ 1.8*y) (by linarith : 0 < lam x)]
  have up : (e+y+E y)/(1-e-y-E y) < 0.44*x+1.28*y := by
    apply (div_lt_iff₀ p.den).2
    have w : 0.78595 < 1-e-y-E y := by linarith
    linarith [mul_lt_mul_of_pos_left w (by positivity : 0 < 0.44*x+1.28*y)]
  have z : 50/41*x*(1.28-3.6*x) < 0.14 := by nlinarith [sq_nonneg (x-8/45)]
  have z' := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ 1.28-3.6*x)
  nlinarith only [p.tri,dn,up,z',mul_lt_mul_of_pos_right z x0,x0]

theorem x_bound {x y m l e : ℝ} (p : Params x y m l e) (hy : 1/32 < y) : x < 5/7 := by
  by_contra! h
  have hpos : 0 < 6*x - 1 - x^2 := by nlinarith [p.x1]
  nlinarith only [h,p.x1,p.cap2,mul_lt_mul_of_pos_right hy hpos]

end SixCover
