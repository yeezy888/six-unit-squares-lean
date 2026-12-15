import SixCover.ThreeGap

/-! The left corner and the projections of the central square in the top-gap case. -/
noncomputable section
namespace SixCover.Three.Top
variable {a z e Δ l d T r : ℝ} {A B D E C F : Square}

/-- The loss on the bottom left exceeds twice the top excess. -/
lemma loss (ha : 0 < a) (ha' : a < 1) (hz : 0 < z) (hz' : z < 4/15)
    (he : N z < e) (he' : e < delta a) (hΔ : Δ < delta z) :
    3*Δ < 4/3*e ∧ 2*Δ < lam a*e := by
  have hn : 0 < 1+z := by linarith
  have hd : 0 < 1-z^2 := by nlinarith
  have hd' : 0 < 1-a^2 := by nlinarith
  have hq : z < a^2*(1+2*z) := by
    have h := he.trans he'
    unfold delta N at h
    rw [div_lt_div_iff₀ hn hd'] at h
    linarith only [h]
  have hq' : z < a*(1-z) := by
    have hs : z*(1+2*z) < (1-z)^2 := by nlinarith
    have h₁ : z^2 < (a*(1-z))^2 := by
      linarith only [mul_lt_mul_of_pos_left hq hz, mul_lt_mul_of_pos_left hs (sq_pos_of_pos ha)]
    nlinarith only [h₁,hz,mul_pos ha (show 0 < 1-z by linarith)]
  have h₂ : delta z < a*N z := by
    unfold delta N
    rw [← mul_div_assoc,div_lt_div_iff₀ hd hn]
    linarith only [mul_lt_mul_of_pos_right hq' (mul_pos hz hn)]
  have h₃ : delta z < 4/9*N z := by
    unfold delta N
    rw [← mul_div_assoc,div_lt_div_iff₀ hd hn]
    linarith only [mul_lt_mul_of_pos_right hz' (mul_pos hz hn),mul_pos hz hn]
  have h₄ : 2*a < lam a := by
    unfold lam
    rw [lt_div_iff₀ hd']
    linarith only [mul_pos ha (sq_pos_of_pos ha)]
  have he₀ : 0 < e := lt_trans (div_pos (by positivity) hn) he
  constructor
  · linarith only [hΔ,h₃,he]
  · linarith only [hΔ,h₂,mul_lt_mul_of_pos_left he ha,mul_lt_mul_of_pos_right h₄ he₀]

lemma left (p : Base A B D E C F) (hj : 2 ≤ lef A+lef E)
    (hl : 1-alpha A < l) (hl' : l ≤ 1) :
    3*(top E-1) < l ∧ bot A < q l-2*(top E-1) := by
  obtain ⟨he,hz,_,_⟩ := p.left_data hj
  obtain ⟨h₁,h₂⟩ := loss p.legA.t0 p.legA.t1 p.legE.t0
    (by linarith only [hz]) he p.legA.delta p.legE.delta
  have h₃ : g (alpha A) = q (1-alpha A) := by
    unfold q g
    rw [show 2-(1-alpha A) = 1+alpha A by ring]
  constructor
  · linarith only [p.legA.cost,p.legA.d1,h₁,hl]
  · linarith only [p.legA.upper,h₂,h₃,qmono hl.le hl']

/-- Projection onto an oblique unit vector, used with either ordering of the axes. -/
private lemma oblique {c s v : ℝ} (hc : 0 < c) (hs : 0 < s) (hcs : c^2+s^2 = 1)
    (h : c+s*v < 1) (hd : c*(1+d)-s*Δ < 1) :
    0 < s/(1+c) ∧ v < s/(1+c) ∧
      (s/(1+c) < 4/15 → Δ < 1/6 → d < s/(1+c)) := by
  have hn : 0 < 1+c := by positivity
  let t := s/(1+c)
  have ht : 0 < t := div_pos hs hn
  have h₁ : t*(1+c) = s := div_mul_cancel₀ s hn.ne'
  have h₂ : t*s = 1-c := by
    apply mul_right_cancel₀ hn.ne'
    linarith only [hcs,congrArg (fun z : ℝ => z*s) h₁]
  refine ⟨ht,(mul_lt_mul_iff_left₀ hs).mp (by linarith only [h,h₂]),?_⟩
  change t < 4/15 → Δ < 1/6 → d < t
  intro ht' hΔ
  have hu : c*(1+t^2) = 1-t^2 := by
    linarith only [h₂,congrArg (fun z : ℝ => z*t) h₁]
  have hw : s*(1+t^2) = 2*t := by
    linarith only [h₁,congrArg (fun z : ℝ => z*t) h₂]
  have h₃ : (1-t^2)*d < 2*t*(t+Δ) := by
    linarith only [mul_lt_mul_of_pos_right hd (show 0 < 1+t^2 by positivity),
      congrArg (fun z : ℝ => z*(1+d)) hu,congrArg (fun z : ℝ => z*Δ) hw]
  have h₄ : 2*(t+Δ) < 1-t^2 := by nlinarith only [ht,ht',hΔ]
  apply (mul_lt_mul_iff_right₀ (by nlinarith only [ht,ht'] : 0 < 1-t^2)).mp
  linarith only [h₃,mul_lt_mul_of_pos_right h₄ ht]

lemma center (hw : C.w < 1) (hΔ : 0 ≤ Δ)
    (hΔ' : Δ < 1/6) (L : C.Contains (-l) 0) (R : C.Contains r 0)
    (M : C.Contains Δ 1) (U : C.Contains T 1) (V : C.Contains 0 (-d)) :
    0 < alpha C ∧ 0 < beta C ∧ alpha C+beta C+alpha C*beta C=1 ∧
    l+T < alpha C ∧ r < beta C+Δ ∧
    (min (alpha C) (beta C) < 4/15 → d < min (alpha C) (beta C)) := by
  have h₁ : C.s+C.c*(l+T) < 1 := by linarith only [(Projection.widths hw U L).1]
  have h₂ : C.c+C.s*(r-Δ) < 1 := by linarith only [(Projection.widths hw M R).2]
  have hc : 0 < C.c := by
    rcases C.hc.eq_or_lt with h|h
    · rw [← h] at h₁
      nlinarith only [h₁,h,C.hcs,C.hs]
    · exact h
  have hs : 0 < C.s := by
    rcases C.hs.eq_or_lt with h|h
    · rw [← h] at h₂
      nlinarith only [h₂,h,C.hcs,hc]
    · exact h
  have hv : C.s*(1+d)-C.c*Δ < 1 := by
    linarith only [(Projection.widths hw M V).1,mul_nonneg hc.le hΔ]
  have hv' : C.c*(1+d)-C.s*Δ < 1 := by linarith only [(Projection.widths hw M V).2]
  obtain ⟨ha,hl',hda⟩ := oblique hs hc (by linarith only [C.hcs]) h₁ hv
  obtain ⟨hb,hr',hdb⟩ := oblique hc hs C.hcs h₂ hv'
  unfold alpha beta
  refine ⟨ha,hb,?_,hl',by linarith only [hr'],?_⟩
  · field_simp
    linarith only [C.hcs]
  · rcases le_total (C.c/(1+C.s)) (C.s/(1+C.c)) with h|h
    · rw [min_eq_left h]
      exact fun h' => hda h' hΔ'
    · rw [min_eq_right h]
      exact fun h' => hdb h' hΔ'

end SixCover.Three.Top
