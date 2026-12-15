import SixCover.Basic

/-! Section 9.3. A diameter obstruction valid for both orientations. -/
namespace SixCover

set_option maxHeartbeats 900000

private theorem highLeft {x y m l e : ℝ} (p : Params x y m l e)
    (hy : 0.19 ≤ y) (ha : 0.37 < x) (hb : x < 0.46) :
    q l < 2.25*x - 0.495 := by
  have x0 := p.x0
  have y0 := p.y0
  have xy : 0 < x-y := by linarith [p.xy]
  have u : 0.1377 < (1-x^2)*y/(1+x*y) := by
    rw [lt_div_iff₀ (by positivity : 0 < 1+x*y)]
    have hp : 0.7884 < 1-x^2 := by nlinarith only [ha,hb]
    nlinarith only [hy,mul_lt_mul_of_pos_right hp y0,mul_lt_mul_of_pos_right hb y0]
  have v : 1.296+8.5*(0.46-x) ≤ 1+(1-2*x)/(x-y) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ xy]
    nlinarith only [hb, sq_nonneg (x-0.46),
      mul_nonneg (show 0 ≤ 0.296+8.5*(0.46-x) by linarith)
        (sub_nonneg.mpr hy)]
  have id : H x * Y x y = (1-x^2)*y/(1+x*y)*(1+(1-2*x)/(x-y)) := by
    unfold H Y
    field_simp
    ring
  have l2 : l < 2.17*x-0.3012 := by
    have hw := mul_lt_mul u v (show 0 < 1.296+8.5*(0.46-x) by linarith) (by positivity)
    linarith only [p.diam,id,hw,hb]
  unfold q
  rw [div_lt_iff₀ (by linarith [p.l1] : 0 < 2-l)]
  nlinarith only [ha,hb,l2,mul_nonneg (sub_nonneg.mpr l2.le)
    (show 0 ≤ 2.25*x-0.495 by linarith)]

theorem high {x y m l e : ℝ} (p : Params x y m l e)
    (hy : 0.19 ≤ y) : False := by
  have x0 := p.x0
  have x1 := p.x1
  have y0 := p.y0
  have y1 := p.y1
  have ha : 0.37 < x := by
    by_contra! h
    nlinarith only [x0,h,p.cap1,mul_nonneg (sub_nonneg.mpr hy)
      (show 0 ≤ 1-2*x^2 by nlinarith)]
  have hb : x < 0.46 := by
    by_contra! h
    nlinarith only [h,x1,p.cap2,mul_nonneg (sub_nonneg.mpr hy)
      (show 0 ≤ 6*x-1-x^2 by nlinarith)]
  have ql := highLeft p hy ha hb
  have nn : x+0.17 ≤ N x := by
    unfold N
    rw [le_div_iff₀ (by linarith : 0 < 1+x)]
    nlinarith only [ha,hb]
  have nl : 3.8*x-0.59 ≤ lam x := by
    unfold lam
    rw [le_div_iff₀ (by nlinarith : 0 < 1-x^2)]
    linarith only [hb, mul_nonneg (sq_nonneg (x-0.45))
      (show 0 ≤ 3.8*x+2.83 by linarith)]
  have ny : 0.319+1.32*(y-0.19) ≤ N y := by
    unfold N
    rw [le_div_iff₀ (by linarith : 0 < 1+y)]
    nlinarith only [hy,y1]
  have kl : K y < 0.039+0.72*(y-0.19) := by
    have ht : 0.86 < 1-2*y^2 := by nlinarith
    unfold K
    rw [div_lt_iff₀ (by linarith : 0 < 1-2*y^2)]
    nlinarith only [hy,y1,mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr ht.le)]
  have d1 : 0.319*(3.8*x-0.59)+0.72*(y-0.19) ≤ lam x * N y := by
    have t := mul_le_mul nl ny (by linarith : 0 ≤ 0.319+1.32*(y-0.19))
      (by linarith : 0 ≤ lam x)
    nlinarith only [t,hy,ha]
  have h := p.gap
  unfold D at h
  linarith only [h,nn,kl,d1,ql,hb]

end SixCover
