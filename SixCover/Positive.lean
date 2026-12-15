import SixCover.Basic

/-! Positive orientation in the common five-point inequality. -/

noncomputable section
namespace SixCover
namespace Positive

private theorem q_mono {r t : ℝ} (h : r ≤ t) (ht : t < 2) : q r ≤ q t := by
  unfold q
  rw [div_le_div_iff₀ (by linarith : 0 < 2-r) (by linarith : 0 < 2-t)]
  linarith

private theorem eps_le {x y m l e : ℝ} (p : Params x y m l e) : e ≤ 0.415 * m := by
  have h := mul_nonneg p.m0 (sub_nonneg.mpr p.m1)
  by_contra! ha
  have hb := mul_pos (sub_pos.mpr ha) (show 0 < e + 0.415*m + 2 by linarith [p.e0, p.m0])
  nlinarith only [h, hb, p.ee, p.m0]

private theorem x_interval {x y m l e : ℝ} (p : Params x y m l e)
    (hx : 0.3 < x) (hy : 1/7 ≤ y) : 1/3 ≤ x ∧ x ≤ 1/2 := by
  constructor
  · by_contra! h
    have hx2 : x^2 < 1/9 := by nlinarith [p.x0]
    have hyx := mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ 1-2*x^2 by linarith)
    nlinarith only [hx2, hyx, p.cap1]
  · have hh : 0 ≤ 6*x-1-x^2 := by nlinarith [p.x1]
    have hyx := mul_nonneg (sub_nonneg.mpr hy) hh
    by_contra! h
    have hp := mul_pos (show 0 < x-1/2 by linarith) (show 0 < 2-x by linarith [p.x1])
    nlinarith only [hp, hyx, p.cap2]

private theorem Y_lower {x y m l e : ℝ} (p : Params x y m l e)
    (hx : x ≤ 1/2) (hy : 1/7 ≤ y) : (1-x)/4 ≤ Y x y := by
  have hx0 := p.x0
  have hy0 := p.y0
  have hd : 0 < (x-y)*(1+x*y) := mul_pos (sub_pos.mpr p.xy) (by positivity)
  have h₁ : (1-x)*(x-y) ≤ x*(1-x-y) := by
    nlinarith only [mul_nonneg hy0.le (show 0 ≤ 1-2*x by linarith)]
  have h₂ : 1+x*y ≤ 8*y := by nlinarith [p.x1]
  unfold Y
  rw [le_div_iff₀ hd]
  have h₃ := mul_le_mul_of_nonneg_right h₁ hy0.le
  have h₄ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg
    (sub_nonneg.mpr p.x1.le) (sub_nonneg.mpr p.xy.le))
  linarith only [h₃, h₄]

private theorem large_left {x y m l e : ℝ} (p : Params x y m l e) (s : Plus x y m l e)
    (hx : x ≤ 1/2) (hy : 1/7 ≤ y) : l ≤ 491/252*x - 79/294 := by
  have he := eps_le p
  have t₁ := mul_nonneg (sub_nonneg.mpr p.m1) (sub_nonneg.mpr p.yhi.le)
  have hx0 := p.x0
  have hH : 0 ≤ H x := by
    exact div_nonneg (by nlinarith [p.x1]) (by positivity)
  have t₂ := mul_le_mul_of_nonneg_left (Y_lower p hx hy) (show 0 ≤ H x+1 by linarith)
  have bound : l ≤ x+5/12-(H x+1)*(1-x)/4 := by
    linarith only [he, t₁, t₂, s.p3]
  refine le_trans bound ?_
  unfold H
  have ht := mul_nonneg (sq_nonneg (7*x-3)) (show 0 ≤ 9*x+49 by linarith)
  field_simp
  linarith only [ht]

private theorem large_D {x y : ℝ} (hx : 1/3 ≤ x) (hx' : x ≤ 1/2)
    (hy : 1/7 ≤ y) (hy' : y < 0.19) :
    x + 1/6 + (1421*x-189)/1600 - 1/47 ≤ D x y - K y := by
  have xden : 0 < 1-x^2 := by nlinarith
  have yden : 0 < 1-2*y^2 := by nlinarith
  have n₁ : x+1/6 ≤ N x := by
    unfold N
    rw [le_div_iff₀ (by linarith : 0 < 1+x)]
    nlinarith
  have n₂ : 1/4 + (y-1/7) ≤ N y := by
    unfold N
    rw [le_div_iff₀ (by linarith : 0 < 1+y)]
    nlinarith
  have t₁ : (1421*x-189)/400 ≤ lam x := by
    unfold lam
    rw [le_div_iff₀ xden]
    linarith only [mul_nonneg (sq_nonneg (7*x-3)) (show 0 ≤ 29*x+21 by linarith)]
  have t₂ : 1/2 ≤ lam x := by linarith
  have t₃ := mul_le_mul_of_nonneg_left n₂ (show 0 ≤ lam x by linarith)
  have t₄ := mul_le_mul_of_nonneg_right t₂ (sub_nonneg.mpr hy)
  have k : K y ≤ 1/47 + (y-1/7)/2 := by
    unfold K
    rw [div_le_iff₀ yden]
    have h := mul_nonneg (show 0 ≤ 7*y-1 by linarith)
      (show 0 ≤ 33-94*y^2-98*y by nlinarith)
    linarith only [h]
  unfold D
  linarith only [n₁, t₁, t₃, t₄, k]

private theorem large_gap {x : ℝ} (hx : 1/3 ≤ x) (hx' : x ≤ 1/2) :
    q (491/252*x - 79/294) ≤
      x + 1/6 + (1421*x-189)/1600 - 1/47 - 5/12 := by
  unfold q
  rw [div_le_iff₀ (by linarith : 0 < 2 - (491/252*x - 79/294))]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx'), hx]

theorem exclude_large {x y m l e : ℝ} (p : Params x y m l e) (s : Plus x y m l e)
    (hx : 0.3 < x) (hy : 1/7 ≤ y) (hy' : y < 0.19) : False := by
  obtain ⟨x₁, x₂⟩ := x_interval p hx hy
  have qa := q_mono (large_left p s x₂ hy) (by linarith)
  linarith only [qa, large_gap x₁ x₂, large_D x₁ x₂ hy hy', p.gap]


/- For small y, a is the tangent of half the inclination and t = 7y
   is the interpolation weight between y = 0 and y = 1/7. -/

private theorem half_angle {x y m l e : ℝ} (p : Params x y m l e) (hm : 0.56 < m) :
    ∃ a : ℝ, 1/4 ≤ a ∧ a ≤ 5/12 ∧ e = a*m ∧ 1+e-m = g a ∧
      m = lam a ∧ 1/m = H a := by
  have mpos : 0 < m := by linarith
  let a := e/m
  have ea : e = a*m := (div_mul_cancel₀ e mpos.ne').symm
  have ea' : m = a*(2+e) := by
    apply mul_right_cancel₀ mpos.ne'
    linarith only [p.ee, congrArg (fun u : ℝ => u*(2+e)) ea]
  have eq : m*(1-a^2) = 2*a := by
    linarith only [ea', congrArg (fun u : ℝ => a*u) ea]
  have a0 : 0 ≤ a := div_nonneg p.e0 mpos.le
  have a1 : a ≤ 5/12 := by
    unfold a
    rw [div_le_iff₀ mpos]
    linarith [eps_le p]
  have a2 : 1/4 ≤ a := by
    by_contra! ha
    have h : 0 ≤ (1/16-a^2)*m :=
      mul_nonneg (by nlinarith) mpos.le
    linarith only [h, eq, ha, hm]
  refine ⟨a, a2, a1, ea, ?_, ?_, ?_⟩
  · unfold g
    rw [eq_div_iff (by linarith : 1+a ≠ 0)]
    linarith only [ea, ea']
  · unfold lam
    exact (eq_div_iff (by nlinarith : 1-a^2 ≠ 0)).mpr eq
  · unfold H
    rw [div_eq_div_iff mpos.ne' (by linarith : 2*a ≠ 0)]
    linarith only [eq]

private theorem q_secant {r u t : ℝ} (hr : r < 2) (hu : u < 2)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    q ((1-t)*r+t*u) ≤ (1-t)*q r + t*q u := by
  have d₁ : 0 < 2-r := by linarith
  have d₂ : 0 < 2-u := by linarith
  have d₃ : 0 < 2-((1-t)*r+t*u) := by
    linarith only [mul_le_mul_of_nonneg_left (le_max_left r u) (sub_nonneg.mpr ht'),
      mul_le_mul_of_nonneg_left (le_max_right r u) ht, max_lt hr hu]
  unfold q
  field_simp
  linarith only [mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht')) (sq_nonneg (r-u))]

private theorem w_identity {a : ℝ} (ha : 1/4 ≤ a) :
    a + H a/7 = (13*a^2+1)/(14*a) := by
  have h : 0 < a := by linarith
  unfold H
  field_simp
  ring

private theorem b_identity {a : ℝ} (ha : 1/4 ≤ a) (ha' : a ≤ 5/12) :
    g a + lam a/7 = (7*a^2-12*a+7)/(7*(1-a^2)) := by
  have h : 0 < a := by linarith
  have hd : 0 < 1-a^2 := by nlinarith
  unfold g lam
  field_simp
  ring

private theorem small_ranges {a : ℝ} (ha : 1/4 ≤ a) (ha' : a ≤ 5/12) :
    a ≤ a+H a/7 ∧ a+H a/7 ≤ (17*a+32)/70 ∧
      g a ≤ g a+lam a/7 ∧ g a+lam a/7 ≤ 1 := by
  have a0 : 0 < a := by linarith
  have hd : 0 < 1-a^2 := by nlinarith
  have h := mul_nonneg (show 0 ≤ 4*a-1 by linarith) (show 0 ≤ 5-12*a by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold H
    exact le_add_of_nonneg_right (by positivity)
  · rw [w_identity ha, div_le_iff₀ (by positivity : 0 < 14*a)]
    linarith only [h]
  · unfold lam
    exact le_add_of_nonneg_right (by positivity)
  · rw [b_identity ha ha', div_le_iff₀ (by positivity : 0 < 7*(1-a^2))]
    nlinarith

-- The next two proofs use the affine secants at a = 1/4 and a = 5/12.
private theorem at_zero {a : ℝ} (ha : 1/4 ≤ a) (ha' : a ≤ 5/12) :
    5/12 ≤ 1-q a-q (g a) := by
  have h := mul_nonneg (show 0 ≤ 4*a-1 by linarith) (show 0 ≤ 5-12*a by linarith)
  have h₁ : q a ≤ (96*a-5)/133 := by
    unfold q
    rw [div_le_iff₀ (by linarith : 0 < 2-a)]
    linarith only [h]
  have h₂ : q (g a) ≤ (43-64*a)/63 := by
    have hg : g a ≤ 1 := by
      unfold g
      rw [div_le_iff₀ (by linarith : 0 < 1+a)]
      linarith
    unfold q
    rw [div_le_iff₀ (by linarith : 0 < 2-g a)]
    have hd : 0 < 1+a := by linarith
    unfold g
    field_simp
    linarith only [h]
  linarith only [h₁, h₂, ha]

private theorem at_seventh {a : ℝ} (ha : 1/4 ≤ a) (ha' : a ≤ 5/12) :
    5/12 ≤ 1-q (a+H a/7)-q (g a+lam a/7) + (32-40*(a+H a/7))/36 - 1/47 := by
  have a0 : 0 < a := by linarith
  have hd : 0 < 1-a^2 := by nlinarith
  have h := mul_nonneg (show 0 ≤ 4*a-1 by linarith) (show 0 ≤ 5-12*a by linarith)
  obtain ⟨_, hw, _, hb⟩ := small_ranges ha ha'
  have h₁ : q (a+H a/7) ≤ (3264*a+4201)/14359 := by
    unfold q
    rw [div_le_iff₀ (by linarith : 0 < 2-(a+H a/7)), w_identity ha]
    field_simp
    linarith only [mul_nonneg h (show 0 ≤ 221*a+928 by linarith)]
  have h₂ : q (g a+lam a/7) ≤ (38999-42112*a)/55739 := by
    unfold q
    rw [div_le_iff₀ (by linarith : 0 < 2-(g a+lam a/7)), b_identity ha ha']
    field_simp
    linarith only [mul_nonneg h (show 0 ≤ 837-658*a by linarith)]
  linarith only [h₁, h₂, hw, ha]

private theorem small_K {y : ℝ} (hy : 0 < y) (hy' : y ≤ 1/7) :
    K y ≤ 7*y/47 := by
  unfold K
  rw [div_le_iff₀ (by nlinarith : 0 < 1-2*y^2)]
  linarith only [mul_nonneg (mul_nonneg hy.le (show 0 ≤ 1-7*y by linarith))
    (show 0 ≤ 2*y+7 by linarith)]

private theorem small_lam {x y w : ℝ} (hx : 0 < x) (hx' : x < 1)
    (hy : 0 < y) (hy' : y ≤ 1/7) (hw : 1-x ≤ w) (hw' : w ≤ 4/5) :
    7*y*((32-40*w)/36) ≤ lam x * N y := by
  have xden : 0 < 1-x^2 := by nlinarith
  have h₁ : (32-40*w)/9 ≤ lam x := by
    have tangent : (40*x-8)/9 ≤ lam x := by
      unfold lam
      rw [le_div_iff₀ xden]
      linarith only [mul_nonneg (sq_nonneg (2*x-1)) (show 0 ≤ 5*x+4 by linarith)]
    linarith
  have h₂ : 7*y/4 ≤ N y := by
    unfold N
    rw [le_div_iff₀ (by positivity : 0 < 1+y)]
    nlinarith
  have ht := mul_le_mul h₁ h₂ (by positivity) (show 0 ≤ lam x by linarith)
  linarith only [ht]

private theorem small_interpolation {a y : ℝ} (ha : 1/4 ≤ a) (ha' : a ≤ 5/12)
    (hy : 0 < y) (hy' : y ≤ 1/7) :
    5/12 ≤ 1 - q (a+H a*y) - q (g a+lam a*y) + 7*y*((32-40*(a+H a/7))/36) - 7*y/47 := by
  obtain ⟨_, hw, hg, hb⟩ := small_ranges ha ha'
  have ht : 0 ≤ 7*y := by positivity
  have ht' : 7*y ≤ 1 := by linarith
  have h₁ := q_secant (show a < 2 by linarith) (show a+H a/7 < 2 by linarith) ht ht'
  have h₂ := q_secant (show g a < 2 by linarith) (show g a+lam a/7 < 2 by linarith) ht ht'
  rw [show (1-7*y)*a+7*y*(a+H a/7) = a+H a*y by ring] at h₁
  rw [show (1-7*y)*g a+7*y*(g a+lam a/7) = g a+lam a*y by ring] at h₂
  have h₃ := mul_le_mul_of_nonneg_left (at_zero ha ha') (sub_nonneg.mpr ht')
  have h₄ := mul_le_mul_of_nonneg_left (at_seventh ha ha') ht
  linarith only [h₁, h₂, h₃, h₄]

theorem exclude_small {x y m l e : ℝ} (p : Params x y m l e) (s : Plus x y m l e)
    (hy' : y ≤ 1/7) (hm : 0.56 < m) : False := by
  obtain ⟨a, ha, ha', he, hg, hm', hH⟩ := half_angle p hm
  have mpos : 0 < m := by linarith
  have h₁ : 1-x ≤ a+H a*y := by
    rw [← hH, show (1/m)*y = y/m by ring]
    have h : 1-x-a ≤ y/m := by
      rw [le_div_iff₀ mpos]
      linarith only [he, s.p1]
    linarith
  have h₂ : l ≤ g a+lam a*y := by
    rw [← hg, ← hm']
    linarith only [s.p2]
  obtain ⟨_, hw, _, hb⟩ := small_ranges ha ha'
  have h₃ : a+H a*y ≤ a+H a/7 := by
    have h : 0 ≤ H a := by rw [← hH]; positivity
    linarith only [mul_le_mul_of_nonneg_left hy' h]
  have h₄ : g a+lam a*y ≤ g a+lam a/7 := by
    rw [← hm']
    linarith only [mul_le_mul_of_nonneg_left hy' mpos.le]
  have q₁ := q_mono h₁ (by linarith)
  have q₂ := q_mono h₂ (by linarith)
  have n : N x = 1 - q (1-x) := by
    have hx := p.x0
    have h : 0 < 2-(1-x) := by linarith
    unfold N q
    field_simp
    ring
  have lam_lb := small_lam p.x0 p.x1 p.y0 hy' (h₁.trans h₃) (by linarith)
  have gap := p.gap
  unfold D at gap
  linarith only [gap, q₁, q₂, n, lam_lb, small_K p.y0 hy',
    small_interpolation ha ha' p.y0 hy']

end Positive

/-- The two auxiliary bounds on x from above and y from below are unnecessary
    in this orientation, but are retained in the common interface. -/
theorem exclude_positive {x y m l e : ℝ} (p : Params x y m l e)
    (s : Plus x y m l e) (hx : 0.3 < x) (hx' : x < 5/7) (hy : 1/32 < y)
    (hy' : y < 0.19) (hm : 0.56 < m) : False := by
  have _commonBounds := And.intro hx' hy
  rcases le_total y (1/7) with h | h
  · exact Positive.exclude_small p s h hm
  · exact Positive.exclude_large p s hx h hy'

end SixCover
