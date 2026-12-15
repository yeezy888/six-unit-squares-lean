import SixCover.Chords

/-! Section 3. Three bounds for a square containing a midpoint and the centre.
    The adjacent-midpoint cases use scalar inequalities for the covered lengths. -/

noncomputable section
namespace SixCover
namespace Axial

/-- One inequality for the combined side length a+b and two central reaches.
    The same four projections work after reversing the transverse direction. -/
private theorem arms {c s r a b u : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s)
    (hcs : c^2+s^2 = 1) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (h₁ : c*(1+r) < 1) (h₂ : s*(1+r) < 1)
    (h₃ : s*(1+r)+c*a < 1) (h₄ : c+s*(b+u) < 1) : a+b+r+u < 1 := by
  obtain ⟨_, _, hρ, t, _, ht, ht', hct, hst⟩ := Corner.half_angle hc hs hcs hr h₁ h₂
  have h₃' : s*(1+r)+c*(1-(1-a)) < 1 := by linarith only [h₃]
  obtain ⟨hδ, _, htu, hd, _⟩ := Corner.leg_bounds ht ht' hct hst h₁ h₂ h₃' h₄
  have hleg : 1-a-t > 11/8*r :=
    (Corner.cost ht ht' hr (by linarith only [ha]) hρ hδ hd).2.2.1
  linarith only [htu, hleg, hr]

/-- Coordinates are in the original target. The left segment runs from
    (-1,-b) to (-1,a), with a,b ≥ 0. The right reach r can be zero. -/
theorem axial {C : Square} {a b r u v : ℝ} (hw : C.w < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hL : C.Contains (-1) 0) (hP : C.Contains (-1) a) (hM : C.Contains (-1) (-b))
    (hR : C.Contains r 0) (hU : C.Contains 0 u) (hD : C.Contains 0 (-v)) :
    a+b+u+v < 1 ∧ a+b+r+u < 1 ∧ a+b+r+v < 1 := by
  have h₁ : C.c*(1+r) < 1 := by linarith only [(Projection.widths hw hR hL).1]
  have h₂ : C.s*(1+r) < 1 := by linarith only [(Projection.widths hw hL hR).2]
  have h₃ : C.s*(1+r)+C.c*a < 1 := by linarith only [(Projection.widths hw hP hR).2]
  have h₄ : C.c+C.s*(b+u) < 1 := by linarith only [(Projection.widths hw hU hM).1]
  have k₃ : C.c*(1+r)+C.s*b < 1 := by linarith only [(Projection.widths hw hR hM).1]
  have k₄ : C.s+C.c*(a+v) < 1 := by linarith only [(Projection.widths hw hP hD).2]
  have hsc : C.s^2+C.c^2 = 1 := by linarith only [C.hcs]
  have hU' : C.Contains (-1+1) u := by simpa using hU
  have hD' : C.Contains (-1+1) (-v) := by simpa using hD
  refine ⟨?_, arms C.hc C.hs C.hcs ha hr h₁ h₂ h₃ h₄, ?_⟩
  · linarith only [Chords.vertical hw hM hP hD' hU']
  · linarith only [arms C.hs C.hc hsc hb hr h₂ h₁ k₃ k₄]

/-- Bottom midpoint and centre: the two endpoints of the lower chord are
    (a,-1) and (-b,-1), and r,u denote the right and upper reaches. -/
theorem bottom {F : Square} {a b r u : ℝ} (hw : F.w < 1)
    (ha : 0 ≤ a) (hu : 0 ≤ u)
    (hB : F.Contains 0 (-1)) (hP : F.Contains a (-1)) (hM : F.Contains (-b) (-1))
    (hR : F.Contains r 0) (hU : F.Contains 0 u) : a+b+r+u < 1 := by
  have h₁ : F.s*(1+u) < 1 := by linarith only [(Projection.widths hw hU hB).1]
  have h₂ : F.c*(1+u) < 1 := by linarith only [(Projection.widths hw hU hB).2]
  have h₃ : F.c*(1+u)+F.s*a < 1 := by linarith only [(Projection.widths hw hU hP).2]
  have h₄ : F.s+F.c*(b+r) < 1 := by linarith only [(Projection.widths hw hR hM).1]
  have hsc : F.s^2+F.c^2 = 1 := by linarith only [F.hcs]
  linarith only [arms F.hs F.hc hsc ha hu h₁ h₂ h₃ h₄]

/-- If both centre squares contain adjacent midpoints, the total length
    allowed for their union on the six lines is less than four. -/
theorem common_center {l b r u r' u' : ℝ}
    (hr : 0 ≤ r) (hu : 0 ≤ u) (hr' : 0 ≤ r') (hu' : 0 ≤ u')
    (hC : l+r+u < 1) (hF : b+r'+u' < 1) :
    2+l+b+max r r'+max u u' < 4 := by
  have h₁ : max r r' ≤ r+r' := max_le (by linarith) (by linarith)
  have h₂ : max u u' ≤ u+u' := max_le (by linarith) (by linarith)
  linarith

/-- Bottom chord and horizontal segment constraints. The disjunction treats
    an empty central intersection separately from two nonempty chords. -/
theorem floating {b d₂ f : ℝ} (hb : d₂ < b) (hd : d₂ ≤ 1)
    (hf : f = 0 ∨ b+f < 1) : f ≤ 1-d₂ := by
  rcases hf with hf | hf <;> linarith

theorem case_TL_TR {a b r u d₄ u₄ : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hC : a+b+r+u < 1) (hL : d₄ ≤ a) (hU : 1-u₄ ≤ u) (h₄ : u₄ < d₄) :
    False := by
  linarith

theorem case_TL_BR {a b r u f q e₂ u₂ d₂ e₄ u₄ d₄ : ℝ}
    (hb : 0 ≤ b) (hC : a+b+r+u < 1) (hL : d₄ ≤ a)
    (h₂ : e₂+u₂ < d₂) (h₄ : e₄+u₄ < d₄) (hf : f ≤ 1-d₂)
    (hq : q ≤ 2) (hcover : 4 ≤ q+(e₂+u₂)+(e₄+u₄)+(r+u)+f) : False := by
  linarith

theorem case_TR_BR {a b r u f e₂ u₂ d₂ u₃ d₃ D J : ℝ}
    (hb : 0 ≤ b) (hC : a+b+r+u < 1)
    (h₂ : e₂+u₂ < d₂) (h₃ : u₃ < d₃) (hjoin : d₃ ≤ e₂) (hf : f ≤ 1-d₂)
    (hr : 1 ≤ r+u₂+f) (hD : D < 1) (hJ : J = 0 ∨ D+J < 1)
    (hL : 1-D ≤ a) (hU : 1-u₃-J ≤ u) : False := by
  rcases hJ with hJ | hJ <;> linarith

end Axial
end SixCover
