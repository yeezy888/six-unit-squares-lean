import SixCover.Basic

/-! Section 9.2, small central tilt and small vertical parameter. -/
namespace SixCover

set_option maxHeartbeats 900000

theorem exclude_small_m {x y m l e : ℝ} (p : Params x y m l e)
    (hx : 0.3 < x) (hy : y ≤ 1/32) (hm : m < 2/5) : False := by
  have x0 := p.x0
  have x1 := p.x1
  have m0 := p.m0
  have y0 := p.y0
  have hd : 0 < 1 - 2*y^2 := by nlinarith
  have k0 : 0 ≤ K y := div_nonneg (sq_nonneg _) hd.le
  have k1 : K y < 0.001 := by
    unfold K
    rw [div_lt_iff₀ hd]
    nlinarith
  have e1 : E y < K y := by
    unfold E
    rw [div_lt_iff₀ (by nlinarith only [k0,k1] : 0 < 1-K y ^ 2)]
    have kp : 0 < K y := div_pos (pow_pos y0 _) hd
    nlinarith only [k1,kp,mul_lt_mul_of_pos_left
      (show 0.9 < 1-K y ^ 2 by nlinarith only [k1,k0]) kp]
  have et : e < 0.08 := by nlinarith [p.el]
  have dn : N x < D x y := by
    unfold D
    have hp : 0 < 1-x^2 := by nlinarith
    unfold lam N
    exact lt_add_of_pos_right _ (by positivity)
  have ld : 0 < 2-l := by linarith [p.l1]
  have xd : 0 < 1+x := by linarith
  by_cases hx3 : x ≤ 3/4
  · have hl : q l < q (x+0.08) := by
      unfold q
      rw [div_lt_div_iff₀ ld (by linarith : 0 < 2-(x+0.08))]
      nlinarith only [p.chord,et]
    have hq : 0.141 < N x - q (x+0.08) := by
      unfold N q
      rw [lt_sub_iff_add_lt, lt_div_iff₀ xd, add_mul, div_mul_eq_mul_div, add_comm,
        ← lt_sub_iff_add_lt, div_lt_iff₀ (by linarith : 0 < 2-(x+0.08))]
      nlinarith only [hx,hx3]
    have hu : D x y - q l - K y < 0.13 := by
      refine lt_trans p.tri ?_
      rw [div_lt_iff₀ p.den]
      linarith
    linarith
  let w := 1-x
  have w0 : 0 < w := by dsimp [w]; linarith
  have w1 : w < 1/4 := by dsimp [w]; linarith
  have yw : y < 0.086*w := by
    have hyw : y*(4-4*w-w^2) < w^2 := by
      dsimp [w]
      linarith only [p.cap2]
    have : 0.086*(4-4*w-w^2) > w := by nlinarith only [w0,w1]
    nlinarith only [hyw,mul_lt_mul_of_pos_right this y0, w0]
  have k2 : K y < 0.023*y := by
    unfold K
    rw [div_lt_iff₀ hd]
    have : y < 0.023*(1-2*y^2) := by nlinarith only [y0,yw,w1,hy]
    nlinarith only [mul_lt_mul_of_pos_left this y0]
  have ly : l < 1-y := by
    by_contra! h
    have ha : (l+w)*(1-y) < 1 := by dsimp [w]; linarith only [p.area]
    nlinarith only [ha,yw,y0,hy,w0,w1,sq_nonneg y,
      mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ 1-y)]
  let n := max w m
  have wn : w ≤ n := le_max_left _ _
  have mn : m ≤ n := le_max_right _ _
  have n0 : 0 < n := lt_of_lt_of_le w0 wn
  have n1 : n < 0.4 := max_lt (by linarith) (by linarith)
  have e2 : e ≤ 0.2*n := by nlinarith only [p.el,n1,mn,m0]
  have l2 : 0.77*n < 1-l := by
    rcases le_total m w with h|h
    · have hn : n = w := max_eq_left h
      have : l < 1-w+e := by dsimp [w]; linarith only [p.chord]
      linarith
    · have hn : n = m := max_eq_right h
      have yl : y < 0.03 := by linarith only [yw,w1]
      nlinarith only [hn,p.left ly,e2,mul_lt_mul_of_pos_left yl
        (by linarith only [hn,n0] : 0 < m)]
  have ql : 1.17*n < 1-q l := by
    unfold q
    rw [lt_sub_iff_add_lt, add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ ld]
    nlinarith only [l2,n1,n0,mul_nonneg (sub_nonneg.mpr l2.le)
      (show 0 ≤ 2-1.17*n by linarith only [n1])]
  have nx : 1-4/7*n ≤ N x := by
    unfold N
    rw [le_div_iff₀ xd]
    have : 1-x ≤ n := wn
    nlinarith only [this,n0,hx3]
  have hu : D x y - q l - K y < 0.33*n := by
    refine lt_trans p.tri ?_
    rw [div_lt_iff₀ p.den]
    have : 0.88 < 1-e-y-E y := by linarith
    linarith [mul_lt_mul_of_pos_left this n0]
  linarith

end SixCover
