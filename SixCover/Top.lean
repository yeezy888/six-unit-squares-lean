import SixCover.TopBound
import SixCover.TopLeft
import SixCover.TopSum

/-! Section 5. A gap on the top edge would force too long a chord on the bottom edge. -/
noncomputable section
namespace SixCover.Three
variable {A B D E C F : Square}

private lemma by_diameter (p : Base A B D E C F) (h : bot A+bot B < 7/12) : False := by
  have k := distance p.f p.endB p.endA
  linarith only [k,h,sq_nonneg (2-(bot A+bot B)-17/12)]

private lemma by_area (p : Base A B D E C F) {t d : ℝ} (ht : 0 < t) (ht' : t < 4/15)
    (hd : d < t) (h : bot A+bot B < 1-3/2*t) (hf : F.Contains 0 (-d)) : False := by
  have k := Chords.triangle p.f p.endA p.endB hf
  rw [div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2)] at k
  have u := (abs_lt.mp k).2
  have v := mul_lt_mul_of_pos_right (show 1+3/2*t < 2-(bot A+bot B) by linarith only [h])
    (show 0 < 1-d by linarith only [hd,ht'])
  have w := mul_lt_mul_of_pos_left hd (show 0 < 1+3/2*t by positivity)
  linarith only [u,v,w,mul_lt_mul_of_pos_left ht' ht,ht]

/-- In the three-midpoint layout with the residual central square avoiding
the bottom edge, the two top corner squares leave no gap on their common side. -/
theorem top_join (p : Base A B D E C F) (hc : C.Contains 0 0) (hf : ¬ F.Contains 0 0) :
    2 ≤ top D + top E := by
  by_contra! ht
  obtain ⟨hM,hU,hj,hlow⟩ := p.top_gap hc ht
  obtain ⟨r,hr⟩ := p.rightEnd hf
  obtain ⟨d,hd⟩ := p.down hc
  obtain ⟨l,hl,hl',hL⟩ := p.leftEnd hlow
  have hΔ := p.legE.e0
  have hΔ' : top E-1 < 1/6 := by linarith only [(p.left_data hj).2.2.1]
  have hT : top E-1 < 1-top D := by linarith only [ht]
  obtain ⟨hl₁,h₁⟩ := Top.left p hj hl hl'
  obtain ⟨ha,hb,he,hl₂,hr₂,hd₂⟩ := Top.center p.c hΔ hΔ' hL hr.2.2.1 hM hU hd.2.2.1
  have hk : 4*(top E-1) < alpha C := by linarith only [hl₁,hl₂,hT]
  have htr : 1-top D < 1-r := by
    linarith only [he,mul_pos ha hb,hl₂,hr₂,hl₁,hΔ]
  have h₂ := Right.bound (by linarith only [hΔ,hT] : 0 ≤ 1-top D) hr.1 hr.2.1 htr
    (p.right_endpoints hlow hr (by linarith) htr)
  have hs : bot A+bot B < Top.value (alpha C) (beta C) :=
    Top.sum ha hb he hΔ hΔ' hT hl₁ hl₂ hr₂ h₁ h₂
  obtain ⟨big,small⟩ := Top.majorants ha hb he
  rcases lt_or_ge (min (alpha C) (beta C)) (4/15) with h|h
  · have hrd := Top.short ha he hΔ' hk hr₂ h (hd₂ h)
    exact by_area p (lt_min ha hb) h (hd₂ h) (hs.trans_le (small h))
      (p.handoff hlow hr hd hrd htr)
  · exact by_diameter p (hs.trans_le (big h))

end SixCover.Three
