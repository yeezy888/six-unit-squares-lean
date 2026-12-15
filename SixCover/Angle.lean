import SixCover.Wedge

/-! Section 4, the top right square crossing the vertical midline.
The angle estimate is proved both for local strip coordinates and for
the actual square in the global coordinates of the second case. -/
noncomputable section
namespace SixCover.Angle

variable {c s a b w z D R h e₂ Δ : ℝ}

/-- Only the two left-corner bounds on z and Δ are used. -/
theorem left_join (hz : 0 < z) (hn : N z < rho) (hd : Δ < delta z) :
    z < 21/80 ∧ Δ < 3/20 := by
  have hρ : rho < 0.415 := by
    unfold rho
    nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hz' : z < 21/80 := by
    have h₁ := hn.trans hρ
    unfold N at h₁
    rw [div_lt_iff₀ (by positivity : 0 < 1+z)] at h₁
    linarith only [h₁]
  refine ⟨hz',hd.trans ?_⟩
  unfold delta
  rw [div_lt_iff₀ (by nlinarith : 0 < 1-z^2)]
  nlinarith only [hz,hz']

private theorem project (hc : 0 ≤ c) (hs : 0 ≤ s) (hcs : c^2+s^2 = 1)
    (hz : 0 < z) (hz' : z < 21/80) (hd : Δ < 3/20) (he : e₂ < rho)
    (hD : 1-Δ ≤ D) (hR : 1-e₂ ≤ R) (hdef : h = s/(1+c))
    (p₁ : c+s*z < 1) (p₂ : s*D+c*R < 1) (p₃ : s+c*(R-z) < 1) :
    z < h ∧ h < 2/5 ∧ N h-lam h*Δ < e₂ ∧ 15/14*h < N h-lam h*Δ ∧
      (∀ t : ℝ, c+s*t < 1 → t < h) ∧ ¬s+c*(1-z) < 1 := by
  have hρ : rho < 5/12 := by
    unfold rho
    nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hR' : 7/12 < R := by linarith only [he,hR,hρ]
  have hD' : 17/20 < D := by linarith only [hD,hd]
  have hcz : 19/60 < R-z := by linarith only [hR',hz']
  have h₁ : c < 1 := by linarith only [p₁,mul_nonneg hs hz.le]
  have h₂ : s < 1 := by linarith only [p₃,mul_nonneg hc (show 0 ≤ R-z by linarith)]
  have cp : 0 < c := by nlinarith only [hcs,hc,hs,h₂]
  have sp : 0 < s := by nlinarith only [hcs,hc,hs,h₁]
  have ht : h*(1+c) = s := (eq_div_iff (by positivity : 1+c ≠ 0)).mp hdef
  have hu : s*h = 1-c := by
    apply mul_right_cancel₀ (by positivity : 1+c ≠ 0)
    linarith only [hcs,congrArg (fun v : ℝ => s*v) ht]
  have haxis (t : ℝ) (hp : c+s*t < 1) : t < h := by
    apply (mul_lt_mul_iff_right₀ sp).mp
    linarith only [hu,hp]
  have hzh := haxis z p₁
  have hh := hz.trans hzh
  have hg : h < 41/79 := by
    have h₃ : s+c*(19/60) < 1 := by
      linarith only [p₃,mul_lt_mul_of_pos_left hcz cp]
    apply (mul_lt_mul_iff_right₀ cp).mp
    linarith only [mul_lt_mul_of_pos_right h₃ (show 0 < 1+h by positivity),ht,hu]
  have hc' : c*(1+h^2) = 1-h^2 := by
    linarith only [hu,congrArg (fun v : ℝ => v*h) ht]
  have hs' : s*(1+h^2) = 2*h := by
    linarith only [ht,congrArg (fun v : ℝ => v*h) hu]
  have hp : 0 < 1+h^2 := by positivity
  have hpoly : 0 < 19/12*h^2-17/10*h+5/12 := by
    have hq : s*(17/20)+c*(7/12) < 1 := by
      linarith only [p₂,mul_lt_mul_of_pos_left hD' sp,mul_lt_mul_of_pos_left hR' cp]
    linarith only [mul_lt_mul_of_pos_right hq hp,hc',hs']
  have hh' : h < 2/5 := by
    by_contra! hlow
    linarith only [hpoly,mul_nonneg (sub_nonneg.mpr hlow)
      (show 0 ≤ 17/10-19/12*(h+2/5) by linarith only [hg])]
  have hden : 0 < 1-h^2 := by nlinarith only [hh,hh']
  have heq : N h-lam h*Δ = 2*h*(1-h-Δ)/(1-h^2) := by
    unfold N lam
    field_simp
    ring
  refine ⟨hzh,hh',?_,?_,haxis,?_⟩
  · rw [heq,div_lt_iff₀ hden]
    have hq : s*(1-Δ)+c*(1-e₂) < 1 := by
      linarith only [p₂,mul_le_mul_of_nonneg_left hD hs,mul_le_mul_of_nonneg_left hR hc]
    linarith only [mul_lt_mul_of_pos_right hq hp,congrArg (fun v : ℝ => v*(1-e₂)) hc',
      congrArg (fun v : ℝ => v*(1-Δ)) hs']
  · rw [heq,lt_div_iff₀ hden]
    have hq : 0 < 2*(1-h-Δ)-15/14*(1-h^2) := by
      linarith only [sq_nonneg (h-2/5),hh',hd]
    linarith only [mul_pos hh hq]
  · intro H
    linarith only [hcs,mul_lt_mul_of_pos_left p₁ cp,mul_lt_mul_of_pos_left H sp,
      mul_nonneg (sub_nonneg.mpr h₁.le) (sub_nonneg.mpr h₂.le)]

/-- The four required points in coordinates centred at the upper right
corner, with the axes directed leftward and downward. -/
theorem upper_angle (hc : 0 ≤ c) (hs : 0 ≤ s) (hcs : c^2+s^2 = 1) (hw : w < 1)
    (hz : 0 < z) (hn : N z < rho) (hd : Δ < delta z) (he : e₂ < rho)
    (hD : 1-Δ ≤ D) (hR : 1-e₂ ≤ R) (hdef : h = s/(1+c))
    (o : Inside c s a b w 0 0) (L : Inside c s a b w D 0)
    (T : Inside c s a b w 0 R) (P : Inside c s a b w 1 z) :
    z < h ∧ h < 2/5 ∧ N h-lam h*Δ < e₂ ∧ 15/14*h < N h-lam h*Δ ∧
      (∀ t : ℝ, Inside c s a b w 1 t → t < h) ∧ ¬ Inside c s a b w 0 1 := by
  obtain ⟨hz',hd'⟩ := left_join hz hn hd
  obtain ⟨hzh,hh,hM,hm,haxis,hmid⟩ := project hc hs hcs hz hz' hd' he hD hR hdef
    (by linarith only [(Projection.widths hw P o).1])
    (by linarith only [(Projection.widths hw T L).2])
    (by linarith only [(Projection.widths hw T P).2])
  refine ⟨hzh,hh,hM,hm,?_,?_⟩
  · intro t H
    exact haxis t (by linarith only [(Projection.widths hw H o).1])
  · intro H
    exact hmid (by linarith only [(Projection.widths hw H P).2])

/-- The same argument for the actual family, with global coordinates. -/
theorem global_angle {C : Square} {β : ℝ} (p : Wedge C β h Δ)
    (hz : 0 < z) (hn : N z < rho) (hd : Δ < delta z) (he : e₂ < rho)
    (hR : 1-e₂ ≤ R) (T : p.Q₃.Contains 1 (1-R)) (P : p.Q₃.Contains 0 (1-z)) :
    z < h ∧ h < 2/5 ∧ N h-lam h*Δ < e₂ ∧ 15/14*h < N h-lam h*Δ ∧
      (∀ y : ℝ, p.Q₃.Contains 0 y → 1-h < y) ∧ ¬ p.Q₃.Contains 1 0 := by
  obtain ⟨hz',hd'⟩ := left_join hz hn hd
  obtain ⟨hzh,hh,hM,hm,haxis,hmid⟩ :=
    project p.Q₃.hc p.Q₃.hs p.Q₃.hcs hz hz' hd' he p.length hR p.upperAngle
      (by linarith only [(Projection.widths p.small₃ p.rightTop P).1])
      (by linarith only [(Projection.widths p.small₃ p.edge T).2])
      (by linarith only [(Projection.widths p.small₃ P T).2])
  refine ⟨hzh,hh,hM,hm,?_,?_⟩
  · intro y H
    have ht := haxis (1-y) (by linarith only [(Projection.widths p.small₃ p.rightTop H).1])
    linarith only [ht]
  · intro H
    exact hmid (by linarith only [(Projection.widths p.small₃ P H).2])

/-- The right side is joined at the indicated height. Positivity of that
height, obtained from the same angle estimate, forces the midpoint into Q₂. -/
theorem right_midpoint {C : Square} {β : ℝ} (p : Wedge C β h Δ)
    (hz : 0 < z) (hn : N z < rho) (hd : Δ < delta z) (he : e₂ < rho)
    (hR : 1-e₂ ≤ R) (T : p.Q₃.Contains 1 (1-R)) (P : p.Q₃.Contains 0 (1-z))
    (U : p.Q₂.Contains 1 e₂) : p.Q₂.Contains 1 0 := by
  obtain ⟨hzh,_,hM,hm,_⟩ := global_angle p hz hn hd he hR T P
  have hp : 0 ≤ e₂ := by linarith only [hzh,hM,hm,hz]
  have L := p.rightBottom
  unfold Square.Contains Inside at U L ⊢
  exact ⟨by linarith only [L.1,p.Q₂.hs], by linarith only [U.2.1,mul_nonneg p.Q₂.hs hp],
    by linarith only [L.2.2.1,p.Q₂.hc], by linarith only [U.2.2.2,mul_nonneg p.Q₂.hc hp]⟩

end SixCover.Angle
