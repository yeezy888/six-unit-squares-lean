import SixCover.Domain
import SixCover.Projection

/-! Corner estimates from the four local points of section 1. -/

noncomputable section
namespace SixCover
namespace Corner

/-- Directed projection bounds for the long leg, short leg and inward reach. -/
theorem projections {c s a b w e d u : ℝ} (hw : w < 1)
    (o : Inside c s a b w 0 0) (L : Inside c s a b w (1+e) 0)
    (S : Inside c s a b w 0 (1-d)) (U : Inside c s a b w 1 u) :
    c*(1+e) < 1 ∧ s*(1+e) < 1 ∧ s*(1+e)+c*(1-d) < 1 ∧ c+s*u < 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [(Projection.widths hw L o).1]
  · linarith only [(Projection.widths hw o L).2]
  · linarith only [(Projection.widths hw S L).2]
  · linarith only [(Projection.widths hw U o).1]

/-- Both axes are oblique; the diameter bound and half-angle formulas
    follow from the two bounds for the long leg. -/
theorem half_angle {c s e : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) (hcs : c^2+s^2 = 1)
    (he : 0 ≤ e) (h₁ : c*(1+e) < 1) (h₂ : s*(1+e) < 1) :
    0 < c ∧ 0 < s ∧ e < rho ∧
      ∃ t : ℝ, t = s/(1+c) ∧ 0 < t ∧ t < 1 ∧
        c*(1+t^2) = 1-t^2 ∧ s*(1+t^2) = 2*t := by
  have hc1 : c < 1 := by linarith only [h₁, mul_nonneg hc he]
  have hs1 : s < 1 := by linarith only [h₂, mul_nonneg hs he]
  have hc0 : 0 < c := by nlinarith
  have hs0 : 0 < s := by nlinarith
  have hc2 : (c*(1+e))^2 < 1^2 :=
    pow_lt_pow_left₀ h₁ (by positivity) (by decide)
  have hs2 : (s*(1+e))^2 < 1^2 :=
    pow_lt_pow_left₀ h₂ (by positivity) (by decide)
  have hr : e < rho := by
    unfold rho
    rw [lt_sub_iff_add_lt]
    apply Real.lt_sqrt_of_sq_lt
    linarith only [hc2, hs2, congrArg (fun z : ℝ => z*(1+e)^2) hcs]
  let t := s/(1+c)
  have hden : 0 < 1+c := by positivity
  have ht : 0 < t := div_pos hs0 hden
  have ht1 : t < 1 := (div_lt_iff₀ hden).mpr (by linarith)
  have t₁ : t*(1+c) = s := div_mul_cancel₀ s hden.ne'
  have t₂ : t*s = 1-c := by
    apply mul_right_cancel₀ hden.ne'
    linarith only [hcs, congrArg (fun z : ℝ => z*s) t₁]
  refine ⟨hc0, hs0, hr, t, rfl, ht, ht1, ?_, ?_⟩
  · linarith only [t₂, congrArg (fun z : ℝ => z*t) t₁]
  · linarith only [t₁, congrArg (fun z : ℝ => z*t) t₂]

theorem leg_bounds {c s e d u t : ℝ}
    (ht : 0 < t) (ht1 : t < 1)
    (hc : c*(1+t^2) = 1-t^2) (hs : s*(1+t^2) = 2*t)
    (h₁ : c*(1+e) < 1) (h₂ : s*(1+e) < 1)
    (h₃ : s*(1+e)+c*(1-d) < 1) (h₄ : c+s*u < 1) :
    e < delta t ∧ e < (1-t)^2/(2*t) ∧ u < t ∧ d > N t + lam t*e ∧
      1-d < g t - lam t*e := by
  have den : 0 < 1-t^2 := by nlinarith
  have dp : 0 < 1+t^2 := by positivity
  have c₁ := congrArg (fun z : ℝ => z*(1+e)) hc
  have s₁ := congrArg (fun z : ℝ => z*(1+e)) hs
  have c₂ := congrArg (fun z : ℝ => z*(1-d)) hc
  have s₂ := congrArg (fun z : ℝ => z*u) hs
  have hlong : e < delta t := by
    unfold delta
    rw [lt_div_iff₀ den]
    linarith only [mul_lt_mul_of_pos_right h₁ dp, c₁]
  have hsin : e < (1-t)^2/(2*t) := by
    rw [lt_div_iff₀ (by positivity : 0 < 2*t)]
    linarith only [mul_lt_mul_of_pos_right h₂ dp, s₁]
  have hu : u < t := by
    apply (mul_lt_mul_iff_right₀ ht).mp
    linarith only [mul_lt_mul_of_pos_right h₄ dp, hc, s₂]
  have hd : N t + lam t*e < d := by
    have hn : N t * (1-t^2) = 2*t*(1-t) := by
      unfold N
      field_simp
      ring
    have hl : lam t * (1-t^2) = 2*t := div_mul_cancel₀ _ den.ne'
    apply (mul_lt_mul_iff_left₀ den).mp
    linarith only [mul_lt_mul_of_pos_right h₃ dp, c₂, s₁, hn,
      congrArg (fun z : ℝ => z*e) hl]
  have hg : g t = 1-N t := by
    unfold g N
    field_simp
    ring
  exact ⟨hlong, hsin, hu, hd, by linarith only [hg, hd]⟩


/-- The rational lower bound follows from the tangent at t = 1/3
    and 212 (53 t² - 41 t + 8) = (106 t - 41)² + 15. -/
theorem tangent_cost {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    11/8 < (1-t)^2/(2*t) + lam t := by
  have den : 0 < 1-t^2 := by nlinarith
  have h₁ : (45*t-3)/16 ≤ lam t := by
    unfold lam
    rw [le_div_iff₀ den]
    linarith only [mul_nonneg (sq_nonneg (3*t-1)) (show 0 ≤ 5*t+3 by linarith)]
  have h₂ : 11/8-(45*t-3)/16 < (1-t)^2/(2*t) := by
    rw [lt_div_iff₀ (by positivity : 0 < 2*t)]
    linarith only [sq_nonneg (106*t-41)]
  linarith only [h₁, h₂]

/-- This derivation also applies when the long leg stops precisely at the midpoint. -/
theorem cost {e d t : ℝ} (ht : 0 < t) (ht1 : t < 1) (he : 0 ≤ e) (hd : d ≤ 1)
    (hr : e < rho) (hδ : e < delta t) (hleg : d > N t + lam t*e) :
    e < t ∧ t < q d ∧ d-t > 11/8*e ∧ 11/8*e ≥ 4/3*e ∧ d > 7/3*e := by
  have den : 0 < 1-t^2 := by nlinarith
  have hlo : e < t := by
    rcases le_total t rho with h | h
    · have hs : (1+t)^2 ≤ (Real.sqrt 2)^2 := by
        unfold rho at h
        nlinarith only [ht, h, Real.sqrt_nonneg 2]
      have hts : 2*t ≤ 1-t^2 := by
        linarith only [hs, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
      have hdelt : delta t ≤ t := by
        unfold delta
        rw [div_le_iff₀ den]
        linarith only [mul_le_mul_of_nonneg_right hts ht.le]
      exact hδ.trans_le hdelt
    · exact hr.trans_le h
  have htq : t < q d := by
    have hl : 0 ≤ lam t := div_nonneg (by positivity) den.le
    have hn : N t < d := by linarith only [hleg, mul_nonneg hl he]
    unfold N at hn
    rw [div_lt_iff₀ (by positivity : 0 < 1+t)] at hn
    unfold q
    rw [lt_div_iff₀ (by linarith : 0 < 2-d)]
    linarith only [hn]
  have hdiff : 11/8*e < d-t := by
    have iden : delta t * ((1-t)^2/(2*t)) = N t-t := by
      unfold delta N
      field_simp
      ring
    have h₁ := mul_lt_mul_of_pos_right hδ
      (show 0 < (1-t)^2/(2*t) by
        exact div_pos (pow_pos (sub_pos.mpr ht1) 2) (by positivity))
    have h₂ := mul_le_mul_of_nonneg_right (tangent_cost ht ht1).le he
    linarith only [iden, h₁, h₂, hleg]
  exact ⟨hlo, htq, hdiff, by linarith, by linarith⟩

end Corner

/-- Section 1, corner estimate. The square has strip width less than one, and
    its four specified points are expressed in the local coordinates of the corner. -/
theorem corner_estimate {c s a b w e d u : ℝ}
    (hc : 0 ≤ c) (hs : 0 ≤ s) (hcs : c^2+s^2 = 1) (hw : w < 1)
    (he : 0 ≤ e) (hd : d ≤ 1) (hu : 0 ≤ u)
    (o : Inside c s a b w 0 0) (L : Inside c s a b w (1+e) 0)
    (S : Inside c s a b w 0 (1-d)) (U : Inside c s a b w 1 u) :
    0 < c ∧ 0 < s ∧
    ∃ t : ℝ, t = s/(1+c) ∧ 0 < t ∧ t < 1 ∧
      0 ≤ e ∧ e < min rho (min (delta t) ((1-t)^2/(2*t))) ∧
      0 ≤ u ∧ u < t ∧ d > N t + lam t*e ∧ 1-d < g t - lam t*e ∧
      e < t ∧ t < q d ∧ d-t > 11/8*e ∧ 11/8*e ≥ 4/3*e ∧ d > 7/3*e := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := Corner.projections hw o L S U
  obtain ⟨hc0, hs0, hr, t, htdef, ht, ht1, hct, hst⟩ := Corner.half_angle hc hs hcs he h₁ h₂
  obtain ⟨hδ, hsin, htu, hleg, hshort⟩ := Corner.leg_bounds ht ht1 hct hst h₁ h₂ h₃ h₄
  exact ⟨hc0, hs0, t, htdef, ht, ht1, he, lt_min hr (lt_min hδ hsin),
    hu, htu, hleg, hshort, Corner.cost ht ht1 he hd hr hδ hleg⟩

end SixCover
