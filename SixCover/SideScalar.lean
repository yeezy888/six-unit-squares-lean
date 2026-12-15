import SixCover.ThreeJoined

/-! Scalar estimates for the upper half of a side gap. -/
noncomputable section
namespace SixCover.Three.Side
variable {Q : Square} {a b d d₁ e r t η : ℝ}

private lemma substitute (p : Leg Q a d₁ t) (ht : t ≤ 1/2) {γ k : ℝ}
    (hg : 4/3 ≤ γ)
    (h : 0 ≤ 2*t*(1-t)*(1-t^2)+4*t^3-2*γ*t^2*(1-t^2)-k*(1-t^2)^2) :
    γ*a + k < d₁ := by
  have h0 := p.t0
  have hs : 0 < 1-t^2 := by nlinarith
  have hl : lam t ≤ γ := by
    unfold lam
    rw [div_le_iff₀ hs]
    nlinarith only [ht,h0,mul_le_mul_of_nonneg_right hg hs.le]
  have hh : k ≤ N t + (lam t-γ)*delta t := by
    have he : N t * (1-t^2) = 2*t*(1-t) := by
      unfold N
      field_simp
      ring
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hs)).mp
    have hδ : delta t * (1-t^2) = 2*t^2 := div_mul_cancel₀ _ hs.ne'
    have hLam : lam t * (1-t^2) = 2*t := div_mul_cancel₀ _ hs.ne'
    linarith only [h,congrArg (fun x : ℝ => x*(1-t^2)) he,
      congrArg (fun x : ℝ => γ*x*(1-t^2)) hδ,congrArg₂ (· * ·) hLam hδ]
  linarith only [p.lower,hh,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr p.delta.le)]

/-- A two-piece lower bound for the loss of the short leg. -/
lemma leg_cost (p : Leg Q a d₁ t) :
    51/16*a < d₁ ∨ 17/12*a + 51/200 < d₁ := by
  have h0 := p.t0
  rcases le_or_gt t (5/18) with h|h
  · left
    have hpoly : 0 ≤ 67/16*t^3+t^2-67/16*t+1 := by
      have h₁ : 0 ≤ (t-5/18)^2*(t+2*(5/18)) :=
        mul_nonneg (sq_nonneg _) (by positivity)
      linarith only [h,h₁,sq_nonneg (t-5/18)]
    have h₂ := substitute p (by linarith only [h]) (γ := 51/16) (k := 0)
      (by norm_num) (by linarith only [mul_nonneg h0.le hpoly])
    linarith only [h₂]
  right
  rcases le_or_gt t (1/2) with ht|ht
  · apply substitute p ht (by norm_num)
    have hz := sub_pos.mpr h
    linarith only [hz, pow_nonneg hz.le 3, pow_nonneg hz.le 4,
      mul_nonneg hz.le (show 0 ≤ 1/4-(t-5/18) by linarith only [ht])]
  · have hn : 2/3 ≤ N t := by
      unfold N
      rw [le_div_iff₀ (by positivity : 0 < 1+t)]
      linarith only [ht]
    have hl : 4/3 ≤ lam t := by
      unfold lam
      rw [le_div_iff₀ (by nlinarith [p.t1] : 0 < 1-t^2)]
      nlinarith only [ht]
    linarith only [hn,mul_le_mul_of_nonneg_right hl p.e0,p.lower,p.rho,rho_lt]

private theorem xi {l h : ℝ} (hη : 0 < η) (hl : l ≤ η) (hh : η ≤ h)
    (x : ℝ) (hx : l+h ≤ 1-x) (hy : x ≤ l*h) :
    x ≤ 1-η-g η := by
  have he : g η * (1+η) = 1-η := div_mul_cancel₀ _ (by positivity)
  apply (mul_le_mul_iff_left₀ (show 0 < 1+η by positivity)).mp
  linarith only [he,hy,mul_le_mul_of_nonneg_right hx hη.le,
    mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh)]


/-- The angle and the four leg/axis inequalities are incompatible. -/
lemma obstruction (p : Leg Q a d₁ t)
    (hr : 0 < r) (hr' : r < 0.415) (he : 0 ≤ e)
    (hη : 0 < η) (hη' : η < 1)
    (hu : r < lam η * (a+η))
    (hd : d + (1-η-g η) + 4/3*e < a+b)
    (hv : lam η*r + (1-η-g η) + 4/3*e < a+b)
    (hb : 4/3*b ≤ r+e) (hs : d₁ < r+e-4/3*b+17/12*d) : False := by
  let ξ := 1-η-g η
  have hx : ξ * (1+η) = η*(1-η) := by
    unfold ξ
    linarith only [show g η * (1+η) = 1-η from div_mul_cancel₀ _ (by positivity)]
  have hx₀ : 0 ≤ ξ :=
    nonneg_of_mul_nonneg_left (hx.ge.trans' (mul_nonneg hη.le (by linarith))) (by positivity)
  have h₁ : 12/17*d₁-a+ξ < 3/4*r := by
    unfold ξ
    linarith only [hd,hb,hs,he]
  have h₂ : lam η*r + ξ < a + 3/4*r := by
    unfold ξ
    linarith only [hb,hv,he]
  have h₃ : 3/5*a + ξ < 3/4*r := by
    linarith only [h₁,p.et,p.cost,p.e0]
  have hmin : 3/10 < η := by
    by_contra! hn
    have hl : lam η ≤ 2/3 := by
      unfold lam
      rw [div_le_iff₀ (by nlinarith : 0 < 1-η^2)]
      nlinarith only [hη,hn]
    have hh : η/2 ≤ ξ := by
      apply (mul_le_mul_iff_left₀ (show 0 < 1+η by positivity)).mp
      linarith only [hx,mul_nonneg hη.le (show 0 ≤ 1/3-η by linarith only [hn])]
    linarith only [hh,h₃,p.e0,hu,mul_le_mul_of_nonneg_right hl (add_nonneg p.e0 hη.le)]
  have hmax : η ≤ 2/3 := by
    by_contra! hn
    have hl : 2 ≤ lam η := by
      unfold lam
      rw [le_div_iff₀ (by nlinarith : 0 < 1-η^2)]
      nlinarith only [hn]
    linarith only [h₂,h₃,hx₀,mul_le_mul_of_nonneg_right hl hr.le]
  have h₄ : 5/4*a+ξ < 3/4*r := by
    rcases leg_cost p with h|h
    · linarith only [h,h₁]
    · have hl : 2/15 ≤ ξ := xi (l := 1/5) hη (by linarith only [hmin]) hmax _
        (by norm_num) (by norm_num)
      linarith only [hl,h₁,h,hr']
  have hmax' : η ≤ 7/13 := by
    by_contra! hn
    have hl : 27/20 ≤ lam η := by
      unfold lam
      rw [le_div_iff₀ (by nlinarith : 0 < 1-η^2)]
      nlinarith only [hn]
    linarith only [h₂,h₄,hx₀,mul_le_mul_of_nonneg_right hl hr.le]
  have hl : 60/91 ≤ lam η := by
    unfold lam
    rw [le_div_iff₀ (by nlinarith : 0 < 1-η^2)]
    nlinarith only [hmin]
  have hi : 21/130 ≤ ξ := xi hη hmin.le hmax' _ (by norm_num) (by norm_num)
  linarith only [hi,h₂,h₄,mul_le_mul_of_nonneg_right hl hr.le,hr']

end SixCover.Three.Side
