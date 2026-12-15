import SixCover.Basic

/-!
The negative orientation in the five-point lemma.
The branches are separated at x = 0.41. On the right we eliminate m
using an affine upper bound on e. On the left the intersection point
forces both m and y to be large.
-/

noncomputable section
namespace SixCover

namespace Negative

variable {x y m l e : ℝ}

/-- A common upper bound for the short-leg error on the remaining range. -/
lemma K_bound (hy : 0 < y) (hy' : y < 0.19) : K y ≤ 1.09 * y^2 := by
  have hsq := (sq_lt_sq₀ hy.le (by norm_num : (0:ℝ) ≤ 0.19)).mpr hy'
  have hp : 0 < 1 - 2*y^2 := by linarith
  unfold K
  apply (div_le_iff₀ hp).mpr
  have ht : 1 ≤ 1.09 * (1 - 2*y^2) := by linarith
  linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg y)]

lemma lam_lower {a t : ℝ} (ha : 0 < a) (ht : a ≤ t) (ht' : t < 1) :
    lam a ≤ lam t := by
  have ht0 := ha.trans_le ht
  have ha' := ht.trans_lt ht'
  have h₁ : 0 < 1 - a^2 := by nlinarith
  have h₂ : 0 < 1 - t^2 := by nlinarith
  unfold lam
  apply (div_le_div_iff₀ h₁ h₂).mpr
  have hs : 0 ≤ (t-a)*(1+a*t) := mul_nonneg (sub_nonneg.mpr ht) (by positivity)
  linarith only [hs]

/-- The secant between the two extreme slopes, rounded outwards. -/
lemma e_upper (p : Params x y m l e) (hm : 0.56 < m) : e < 0.61*m - 0.195 := by
  have h : 1+e < 1+(0.61*m - 0.195) := by
    apply (sq_lt_sq₀ (by linarith [p.e0]) (by linarith)).mp
    rw [p.ee]
    linarith only [mul_nonneg (sub_nonneg.mpr hm.le) (sub_nonneg.mpr p.m1), hm, p.m1]
  linarith

lemma right_D (hx : 0.41 ≤ x) (hx' : x < 1) (hy : 0 < y) :
    N x + 1.93*y - 1.5*y^2 < D x y := by
  have ht : 1.97 ≤ 2 * lam x := by
    have hs := lam_lower (by norm_num : (0:ℝ) < 0.41) hx hx'
    norm_num [lam] at hs
    unfold lam
    linarith
  have hq : 1.93*y - 1.5*y^2 < 1.97*y/(1+y) := by
    apply (lt_div_iff₀ (by positivity : 0 < 1+y)).mpr
    have hp : 0 < 0.04 - 0.43*y + 1.5*y^2 := by
      linarith only [sq_nonneg (y - 0.43/3)]
    linarith only [mul_pos hy hp]
  have hm : 1.97*y/(1+y) ≤ lam x * N y := by
    unfold N
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity : 0 < 1+y) (by positivity)).mpr
    have h : 1.97*y ≤ lam x * (2*y) := by
      linarith only [mul_le_mul_of_nonneg_right ht hy.le]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  unfold D
  linarith only [hq, hm]

/-- Rational upper bound for q(l) after dropping the slope. -/
def Q (x u : ℝ) : ℝ :=
  (0.61*(x-0.195)-u) / (1.39*(x-0.195)+u)

lemma q_upper (p : Params x y m l e) (s : Minus x y m l e) (hx : 0.41 ≤ x)
    (hy' : y < 0.19) (hm : 0.56 < m) :
    q l < Q x ((0.195-y)*(0.39-y)) := by
  have he := e_upper p hm
  have ha : 0 < 0.195-y := by linarith
  have hb : 0 < 0.39-y := by linarith
  have h₁ : 0.195-y < (0.61-l)*m := by linarith only [s.n2, he]
  have hl : 0 < 0.61-l := by nlinarith [p.m0]
  have h₂ : m*(0.39-y) < x-0.195 := by linarith only [p.diag, he]
  have h₃ : (0.195-y)*(0.39-y) < (0.61-l)*(x-0.195) := by
    linarith only [mul_lt_mul_of_pos_right h₁ hb, mul_lt_mul_of_pos_left h₂ hl]
  have hd : 0 < 1.39*(x-0.195)+(0.195-y)*(0.39-y) := by
    linarith only [mul_pos ha hb, hx]
  unfold q Q
  apply (div_lt_div_iff₀ (by linarith [p.l1] : 0 < 2-l) hd).mpr
  linarith only [h₃]

lemma Q_start {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 0.06) :
    Q 0.41 u < 0.439 - 4*u := by
  unfold Q
  apply (div_lt_iff₀ (by linarith : 0 < 1.39*((0.41:ℝ)-0.195)+u)).mpr
  linarith only [mul_le_mul_of_nonneg_right hu' hu, hu]

/-- Direct comparison of the two rational increments beyond x = 0.41. -/
lemma Q_incr {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 0.06) (hx : 0.41 ≤ x) :
    Q x u - Q 0.41 u ≤ N x - N 0.41 := by
  have hd : 0 < 1.39*(x-0.195)+u := by linarith
  have hv : 0 < 1.39*((0.41:ℝ)-0.195)+u := by linarith
  have hg : u*(1+x)*1.41 ≤ (1.39*(x-0.195)+u)*(1.39*(0.41-0.195)+u) := by
    have hh : 0 ≤ 1.39 * (1.39*((0.41:ℝ)-0.195)+u) - 1.41*u := by linarith
    linarith only [sq_nonneg u, hu', mul_nonneg hh (sub_nonneg.mpr hx)]
  have hw : 0 < 1+x := by linarith
  unfold Q N
  rw [div_sub_div _ _ hd.ne' hv.ne', div_sub_div _ _ hw.ne' (by norm_num)]
  apply (div_le_div_iff₀ (mul_pos hd hv) (mul_pos hw (by norm_num))).mpr
  linarith only [mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr hx)]

lemma exclude_right (p : Params x y m l e) (s : Minus x y m l e)
    (hx : 0.41 ≤ x) (hx' : x < 1) (hy : 1/32 < y) (hy' : y < 0.19) (hm : 0.56 < m) : False := by
  have hu : 0 ≤ (0.195-y)*(0.39-y) := mul_nonneg (by linarith) (by linarith)
  have hu' : (0.195-y)*(0.39-y) ≤ 0.06 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hy.le) (sub_nonneg.mpr hy'.le), hy]
  have hN : 0.58 < N 0.41 := by norm_num [N]
  have hg : 0 < 0.0302 - 0.41*y + 1.41*y^2 := by
    linarith only [sq_nonneg (y - 0.41/2.82)]
  linarith only [p.gap, q_upper p s hx hy' hm, Q_start hu hu', Q_incr hu hu' hx,
    hN, hg, K_bound p.y0 hy', right_D hx hx' p.y0]

/-- Use monotonicity in x of the normalized denominator of Y. -/
lemma Y_at_left (p : Params x y m l e) (hx : x ≤ 0.41) :
    0.82*y*(0.59-y) ≤ Y x y * ((0.41-y)*(1+0.41*y)) := by
  have hx0 := p.x0
  have hy0 := p.y0
  have hxy := sub_pos.mpr p.xy
  have hd : 0 < (x-y)*(1+x*y) := by positivity
  have hY : Y x y * ((x-y)*(1+x*y)) = 2*x*y*(1-x-y) := by
    unfold Y
    exact div_mul_cancel₀ _ hd.ne'
  have h₁ : 0.41*(x-y) ≤ x*(0.41-y) := by
    linarith only [mul_le_mul_of_nonneg_right hx hy0.le]
  have h₂ : 1+x*y ≤ 1+0.41*y := by
    linarith only [mul_le_mul_of_nonneg_right hx hy0.le]
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (by linarith [h₁, hxy])
  apply (mul_le_mul_iff_right₀ hx0).mp
  linarith only [hY, mul_le_mul_of_nonneg_left h₃ p.ylo.le,
    mul_nonneg (mul_nonneg hx0.le hy0.le) (sub_nonneg.mpr hx)]

lemma Y_lower (p : Params x y m l e) (hx : x ≤ 0.41) :
    y*(1.18+0.39*y) ≤ Y x y := by
  have hy := p.y0
  have h : 0 < 0.41-y := by linarith [p.y1]
  apply (mul_le_mul_iff_left₀ (mul_pos h (by positivity : 0 < 1+0.41*y))).mp
  linarith only [Y_at_left p hx, sq_nonneg y, pow_nonneg hy.le 3, pow_nonneg hy.le 4]

lemma H_lower (p : Params x y m l e) (hx : x ≤ 0.41) : 1.014 ≤ H x := by
  have hx0 := p.x0
  unfold H
  apply (le_div_iff₀ (by positivity : 0 < 2*x)).mpr
  linarith only [hx, pow_le_pow_left₀ hx0.le hx 2]

lemma slope_constraint (p : Params x y m l e) (s : Minus x y m l e) (hx : x ≤ 0.41) :
    m*(1-y) - e + (1.014-m)*(y*(1.18+0.39*y)) < 0.41 := by
  have hp : 0 ≤ 1.014-m := by linarith [p.m1]
  have h₁ := mul_le_mul_of_nonneg_left (Y_lower p hx) hp
  have h₂ := mul_le_mul_of_nonneg_right (H_lower p hx) p.ylo.le
  linarith only [hx, h₁, h₂, s.n1]

lemma e_secant_low (p : Params x y m l e) (hm : 0.56 < m) (hm' : m ≤ 0.75) :
    0.19*e ≤ 0.147*(0.75-m)+0.25*(m-0.56) := by
  have h : 0.19*(1+e) ≤ 0.19 + 0.147*(0.75-m)+0.25*(m-0.56) := by
    apply (sq_le_sq₀ (by linarith [p.e0]) (by linarith)).mp
    rw [mul_pow, p.ee]
    linarith only [mul_nonneg (sub_nonneg.mpr hm.le) (sub_nonneg.mpr hm'), hm, hm']
  linarith only [h]

lemma e_secant_high (p : Params x y m l e) (hm : 0.75 < m) :
    e ≤ 0.66*m - 0.245 := by
  have h : 1+e ≤ 1+(0.66*m - 0.245) := by
    apply (sq_le_sq₀ (by linarith [p.e0]) (by linarith)).mp
    rw [p.ee]
    linarith only [mul_nonneg (sub_nonneg.mpr hm.le) (sub_nonneg.mpr p.m1), hm, p.m1]
  linarith only [h]

lemma large_slope (p : Params x y m l e) (s : Minus x y m l e)
    (hx : x ≤ 0.41) (hy' : y < 0.19) (hm : 0.56 < m) : 0.75 < m := by
  by_contra! h
  have hl : 0.41 < 0.56*(1-y) - 0.147 + (1.014-0.56)*(y*(1.18+0.39*y)) := by
    linarith only [sq_nonneg (y-0.07), sq_nonneg y, p.y0]
  have hr : 0.41 < 0.75*(1-y) - 0.25 + (1.014-0.75)*(y*(1.18+0.39*y)) := by
    linarith only [sq_nonneg y, hy']
  linarith only [e_secant_low p hm h, slope_constraint p s hx,
    mul_le_mul_of_nonneg_right hl.le (sub_nonneg.mpr h),
    mul_le_mul_of_nonneg_right hr.le (sub_nonneg.mpr hm.le)]

lemma large_y (p : Params x y m l e) (s : Minus x y m l e)
    (hx : x ≤ 0.41) (hm : 0.75 < m) : 0.175 < y := by
  by_contra! h
  have hl : 0.41 < 0.75*(1-y) - 0.25 + (1.014-0.75)*(y*(1.18+0.39*y)) := by
    linarith only [sq_nonneg y, h]
  have hr : 0.41 < 1*(1-y) - 0.415 + (1.014-1)*(y*(1.18+0.39*y)) := by
    linarith only [sq_nonneg y, h, p.y0]
  linarith only [e_secant_high p hm, slope_constraint p s hx,
    mul_le_mul_of_nonneg_right hl.le (sub_nonneg.mpr p.m1),
    mul_le_mul_of_nonneg_right hr.le (sub_nonneg.mpr hm.le)]

lemma Y_large (p : Params x y m l e) (hx : x ≤ 0.41) (hy : 0.175 < y)
    (hy' : y < 0.19) : 0.23 < Y x y := by
  have hy0 := p.y0
  have h : 0 < 0.41-y := by linarith
  apply (mul_lt_mul_iff_left₀ (mul_pos h (by positivity : 0 < 1+0.41*y))).mp
  linarith only [Y_at_left p hx, hy,
    mul_nonneg (sub_nonneg.mpr hy.le) (sub_nonneg.mpr hy'.le)]

lemma l_upper (p : Params x y m l e) (s : Minus x y m l e)
    (hx : x ≤ 0.41) (hy : 0.175 < y) (hy' : y < 0.19)
    (hm : 0.75 < m) : l < x + 0.13 := by
  have hY := Y_large p hx hy hy'
  have hHY : 1.014 * 0.23 < H x * Y x y := by
    linarith only [hY, mul_le_mul_of_nonneg_right (H_lower p hx) p.ylo.le]
  by_contra! h
  have ht : 1.13 + 1.014 * 0.23 ≤ l + 1-x + H x * Y x y := by
    linarith only [h, hHY]
  linarith only [e_secant_high p hm, mul_le_mul_of_nonneg_left ht p.m0, s.n3, hm, hY]

lemma x_lower (p : Params x y m l e) (hx : 0 < x) (hy : 0.175 < y) : 0.36 < x := by
  by_contra! h
  have ht : x^2 ≤ 0.36^2 := pow_le_pow_left₀ hx.le h 2
  have hs : 0 ≤ 1-2*x^2 := by linarith
  linarith only [ht, p.cap1, mul_le_mul_of_nonneg_right hy.le hs]

/-- Bounds on the small rectangle forced by the tilted square. -/
lemma left_horizontal (p : Params x y m l e) (hx : 0.36 < x)
    (hx' : x ≤ 0.41) (hl : l < x + 0.13) : 0.204 < N x - q l := by
  have hd : 0 < 2 - (x + 0.13) := by linarith
  have hq : q l < q (x+0.13) := by
    unfold q
    have hd₂ : 0 < 2-l := sub_pos.mpr (lt_of_le_of_lt p.l1 (by norm_num))
    apply (div_lt_div_iff₀ hd₂ hd).mpr
    linarith only [hl]
  have h : 0.204 < N x - q (x+0.13) := by
    have ht : 0 < 1+x := by linarith
    unfold q N
    rw [div_sub_div _ _ ht.ne' hd.ne']
    apply (lt_div_iff₀ (mul_pos ht hd)).mpr
    linarith only [hx, hx', mul_nonneg (sub_nonneg.mpr hx.le) (sub_nonneg.mpr hx')]
  linarith only [h, hq]

lemma left_vertical (hx : 0.36 < x) (hx' : x < 1)
    (hy : 0.175 < y) (hy' : y < 0.19) :
    0.212 < lam x * N y - K y := by
  have hv := mul_nonneg (sub_nonneg.mpr hy.le) (sub_nonneg.mpr hy'.le)
  have hl : 0.827 ≤ lam x := by
    have ht := lam_lower (by norm_num : (0:ℝ) < 0.36) hx.le hx'
    exact le_trans (by norm_num [lam]) ht
  have hN : 0.297+1.4*(y-0.175) ≤ N y := by
    unfold N
    apply (le_div_iff₀ (by linarith : 0 < 1+y)).mpr
    linarith only [hy, hy', hv]
  have hprod := mul_le_mul hl hN (by linarith) (by linarith only [hl])
  linarith only [hprod, K_bound (by linarith : 0 < y) hy', hv, hy]

lemma exclude_left (p : Params x y m l e) (s : Minus x y m l e)
    (hx0 : 0 < x) (hx : x ≤ 0.41) (hy' : y < 0.19) (hm : 0.56 < m) : False := by
  have hm₁ := large_slope p s hx hy' hm
  have hy₁ := large_y p s hx hm₁
  have hx₁ := x_lower p hx0 hy₁
  have hl := l_upper p s hx hy₁ hy' hm₁
  have gap := p.gap
  unfold D at gap
  linarith only [gap, left_horizontal p hx₁ hx hl, left_vertical hx₁ p.x1 hy₁ hy']

end Negative

/-- Exclusion of the negative projection orientation after the common reductions. -/
theorem exclude_negative {x y m l e : ℝ} (p : Params x y m l e) (s : Minus x y m l e)
    (hx : 0.3 < x) (hx' : x < 5/7) (hy : 1/32 < y) (hy' : y < 0.19)
    (hm : 0.56 < m) : False := by
  rcases le_total x 0.41 with h | h
  · exact Negative.exclude_left p s (lt_trans (by norm_num) hx) h hy' hm
  · exact Negative.exclude_right p s h (lt_trans hx' (by norm_num)) hy hy' hm

end SixCover
