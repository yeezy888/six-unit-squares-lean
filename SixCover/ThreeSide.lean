import SixCover.ThreeGap

/-! Projections of the central square when a side gap is above its midpoint. -/
noncomputable section
namespace SixCover.Three.Side

theorem angle {C : Square} {u d a r b : ℝ} (hw : C.w < 1) (_ha : 0 ≤ a) (hr : 0 < r)
    (h1 : C.Contains (-1) a) (h2 : C.Contains (-1) b) (h3 : C.Contains r 0)
    (h4 : C.Contains 0 u) (h5 : C.Contains 0 (-d)) :
    ∃ η, 0 < η ∧ η < 1 ∧ r < lam η*(a+η) ∧ u < a+η ∧ d+b < g η ∧ lam η*r+b < g η := by
  have hp : C.c*(1+r)-C.s*a < 1 := by linarith only [(Projection.widths hw h3 h1).1]
  have hq : C.s*(1+r)+C.c*b < 1 := by linarith only [(Projection.widths hw h2 h3).2]
  have cp : 0 < C.c := by
    by_contra! H
    have h₀ := le_antisymm H C.hc
    have hs : C.s = 1 := by nlinarith only [C.hcs,h₀,C.hs]
    rw [h₀,hs] at hq
    linarith only [hq,hr]
  have sp : 0 < C.s := by
    by_contra! H
    have h₀ := le_antisymm H C.hs
    have hc : C.c = 1 := by nlinarith only [C.hcs,h₀,C.hc]
    rw [h₀,hc] at hp
    linarith only [hp,hr]
  let η := C.s/(1+C.c)
  have hη : 0 < η := by unfold η; positivity
  have hη' : η < 1 := by
    unfold η
    rw [div_lt_iff₀ (by positivity : 0 < 1+C.c)]
    nlinarith only [cp,C.hcs,sq_nonneg C.c]
  obtain ⟨hs,hk⟩ := Wedge.slope (Q:=C) (a:=η) cp rfl
  have ht : η*(1+C.c) = C.s := div_mul_cancel₀ _ (by positivity)
  have hg : C.c*g η = 1-C.s := by
    unfold g
    rw [← mul_div_assoc,div_eq_iff (by positivity : 1+η ≠ 0)]
    linarith only [hs,ht]
  refine ⟨η,hη,hη',?_,?_,?_,?_⟩
  · apply (mul_lt_mul_iff_right₀ cp).mp
    rw [← mul_assoc,hk]
    linarith only [hs,hp]
  · apply (mul_lt_mul_iff_right₀ sp).mp
    linarith only [hs,(Projection.widths hw h4 h1).1]
  · apply (mul_lt_mul_iff_right₀ cp).mp
    linarith only [hg,(Projection.widths hw h2 h5).2]
  · apply (mul_lt_mul_iff_right₀ cp).mp
    rw [mul_add,← mul_assoc,hk]
    linarith only [hg,hq]

end SixCover.Three.Side
