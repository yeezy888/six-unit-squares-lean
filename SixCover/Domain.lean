import SixCover.Basic

/-! The angular constraints and the intersection of the two supporting lines. -/

noncomputable section
namespace SixCover

def delta (t : ℝ) : ℝ := 2*t^2/(1-t^2)
def rho : ℝ := Real.sqrt 2 - 1

private theorem rho_lt : rho < 0.415 := by
  unfold rho
  nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

private theorem error_bound {y : ℝ} (hy : 0 < y) (hy' : y < 0.262) : E y < 0.015 := by
  have h : 0 < 1-2*y^2 := by nlinarith
  have h₁ : 0 < K y := div_pos (by positivity) h
  have h₂ : K y < 1/12 := by
    unfold K
    rw [div_lt_iff₀ h]
    nlinarith
  unfold E
  rw [div_lt_iff₀ (by nlinarith : 0 < 1-K y^2)]
  nlinarith

theorem domain {x y : ℝ} (hx : 0 < x) (hx1 : x < 1) (hy : 0 < y) (hy1 : y < 1)
    (cap : N y < min rho (min (delta x) ((1-x)^2/(2*x)))) :
    y < 0.262 ∧ y < x ∧ x + y < 1 ∧ y*(1-2*x^2) < x^2 ∧
    y*(6*x-1-x^2) < (1-x)^2 ∧ 0 < Y x y ∧ Y x y < 0.415 ∧ E y < 0.015 ∧
    rho < 0.415 := by
  obtain ⟨hρ, hrest⟩ := lt_min_iff.mp cap
  obtain ⟨hδ, hsin⟩ := lt_min_iff.mp hrest
  have hn : N y < 0.415 := hρ.trans rho_lt
  have yd : 0 < 1+y := by positivity
  have xd : 0 < 1-x^2 := by nlinarith
  have ys : y < 0.262 := by
    have h := (div_lt_iff₀ yd).mp hn
    linarith only [h]
  have h₁ : y*(1-2*x^2) < x^2 := by
    unfold N delta at hδ
    rw [div_lt_div_iff₀ yd xd] at hδ
    linarith only [hδ]
  have h₂ : y*(6*x-1-x^2) < (1-x)^2 := by
    have h := (div_lt_div_iff₀ yd (by positivity : 0 < 2*x)).mp hsin
    linarith only [h]
  have hyx : y < x := by
    by_cases h : 0.262 ≤ x
    · exact ys.trans_le h
    · have hz := mul_lt_mul_of_pos_right ys (pow_pos hx 2)
      nlinarith only [h₁, hz, mul_lt_mul_of_pos_right (lt_of_not_ge h) hx, hx]
  have hsum : x+y < 1 := by
    by_cases h : x ≤ 1/2
    · linarith
    · have hh : y < N y := by
        unfold N
        rw [lt_div_iff₀ yd]
        nlinarith only [mul_pos hy (sub_pos.mpr hy1)]
      have hh' := (lt_div_iff₀ (by positivity : 0 < 2*x)).mp (hh.trans hsin)
      nlinarith only [hh', mul_pos (show 0 < 3*x-1 by linarith) (sub_pos.mpr hx1)]
  have den : 0 < (x-y)*(1+x*y) := mul_pos (sub_pos.mpr hyx) (by positivity)
  have ypos : 0 < Y x y := by
    exact div_pos (mul_pos (by positivity) (by linarith)) den
  have ycap : Y x y < N y := by
    unfold Y N
    rw [div_lt_div_iff₀ den yd]
    linarith only [mul_lt_mul_of_pos_left h₁ hy]
  exact ⟨ys, hyx, hsum, h₁, h₂, ypos, ycap.trans hn, error_bound hy ys, rho_lt⟩

theorem cross_eq {x y u v : ℝ} (hx : 0 < x) (hx1 : x < 1) (hy : 0 < y)
    (hyx : y < x) (hu : v = lam x * (u-1+x)) (hv : v = lam y * (u-y)) :
    u = 1-x+H x * Y x y ∧ v = Y x y := by
  have xd : 0 < 1-x^2 := by nlinarith
  have yd : 0 < 1-y^2 := by nlinarith
  unfold lam at hu hv
  field_simp at hu hv
  have hv' : v = Y x y := by
    have hd : 0 < (x-y)*(1+x*y) := mul_pos (sub_pos.mpr hyx) (by positivity)
    unfold Y
    rw [eq_div_iff hd.ne']
    linear_combination x*hv - y*hu
  refine ⟨?_, hv'⟩
  rw [← hv']
  unfold H
  field_simp
  linarith only [hu]

end SixCover
