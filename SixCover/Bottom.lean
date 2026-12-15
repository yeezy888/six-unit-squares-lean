import SixCover.FivePoint

/-!
The final reduction of section 8. The sum σ of the two bottom corner
lengths and the bottom chord B₀ replace the abstract gap inequalities.
-/

noncomputable section
namespace SixCover

/-- The angle, incidence and supporting-line conditions of the five-point lemma,
together with the four bottom estimates established in section 8. -/
structure BottomConfiguration (C : Square) (x y l u v B₀ σ : ℝ) : Prop where
  width : C.w < 1
  hx : 0 < x
  hx' : x < 1
  hy : 0 < y
  hy' : y < 1
  cap : N y < min rho (min (delta x) ((1-x)^2/(2*x)))
  hl : 0 < l
  hl' : l ≤ 1
  origin : C.Contains 0 0
  left : C.Contains (-l) 0
  right : C.Contains (1-x) 0
  top : C.Contains 0 (1-y)
  meet : C.Contains u v
  line₁ : v = lam x * (u-1+x)
  line₂ : v = lam y * (u-y)
  base : 2-σ ≤ B₀
  legs : σ < 1+q l+K y-D x y
  triangle : B₀*(1-eps C-y-E y) < 1
  diameter : B₀ < Real.sqrt 2

/-- The diameter and the triangle area estimate for the bottom chord give both upper
bounds on B₀-1. The positive denominator follows from the angular assumptions. -/
theorem bottom_gap {C : Square} {x y l B₀ σ : ℝ}
    (hx : 0 < x) (hx' : x < 1) (hy : 0 < y) (hy' : y < 1)
    (cap : N y < min rho (min (delta x) ((1-x)^2/(2*x))))
    (base : 2-σ ≤ B₀) (legs : σ < 1+q l+K y-D x y)
    (triangle : B₀*(1-eps C-y-E y) < 1) (diameter : B₀ < Real.sqrt 2) :
    D x y-q l-K y < B₀-1 ∧
    B₀-1 < min rho ((eps C+y+E y)/(1-eps C-y-E y)) := by
  obtain ⟨y1, _, _, _, _, _, _, ey, _⟩ := domain hx hx' hy hy' cap
  obtain ⟨_, _, _, e1, _, _⟩ :=
    ratios (m := min C.c C.s / max C.c C.s) (e := eps C) C.hc C.hs C.hcs rfl rfl
  have hd : 0 < 1-eps C-y-E y := by linarith only [e1, y1, ey]
  refine ⟨by linarith only [base, legs], lt_min ?_ ?_⟩
  · unfold rho
    linarith only [diameter]
  · apply (lt_div_iff₀ hd).mpr
    linarith only [triangle]

theorem BottomConfiguration.toConfiguration {C : Square} {x y l u v B₀ σ : ℝ}
    (p : BottomConfiguration C x y l u v B₀ σ) : Configuration C x y l u v B₀ := by
  obtain ⟨lower, upper⟩ := bottom_gap p.hx p.hx' p.hy p.hy' p.cap
    p.base p.legs p.triangle p.diameter
  exact ⟨p.width, p.hx, p.hx', p.hy, p.hy', p.cap, p.hl, p.hl',
    p.origin, p.left, p.right, p.top, p.meet, p.line₁, p.line₂, lower, upper⟩

/-- The last step of the reduction in section 8, using the common five-point lemma. -/
theorem bottom_obstruction (C : Square) (x y l u v B₀ σ : ℝ) :
    ¬ BottomConfiguration C x y l u v B₀ σ := by
  intro p
  exact five_point C x y l u v B₀ p.toConfiguration

/-- In the second case of section 8 there is no loss term on the bottom edge.
These estimates imply the common pair even when the chord length is zero. -/
theorem bottom_exact_bounds {C : Square} {x y l B₀ σ : ℝ}
    (hy : 0 < y) (hy' : y < 0.262) (hB : 0 ≤ B₀)
    (legs : σ < 1+q l-D x y) (triangle : B₀*(1-y-eps C) < 1) :
    σ < 1+q l+K y-D x y ∧ B₀*(1-eps C-y-E y) < 1 := by
  have hd : 0 < 1-2*y^2 := by nlinarith
  have hk : 0 < K y := div_pos (by positivity) hd
  have hk' : K y < 1/12 := by
    unfold K
    apply (div_lt_iff₀ hd).mpr
    nlinarith
  have he : 0 ≤ E y := by
    unfold E
    exact div_nonneg (by positivity) (by nlinarith)
  constructor
  · linarith only [hk, legs]
  · linarith only [mul_nonneg hB he, triangle]

/-- Second case of section 8. The same geometric data entail stronger
bounds for the bottom chord and the two corner legs. -/
structure BottomExact (C : Square) (x y l u v B₀ σ : ℝ) : Prop where
  width : C.w < 1
  hx : 0 < x
  hx' : x < 1
  hy : 0 < y
  hy' : y < 1
  cap : N y < min rho (min (delta x) ((1-x)^2/(2*x)))
  hl : 0 < l
  hl' : l ≤ 1
  origin : C.Contains 0 0
  left : C.Contains (-l) 0
  right : C.Contains (1-x) 0
  top : C.Contains 0 (1-y)
  meet : C.Contains u v
  line₁ : v = lam x * (u-1+x)
  line₂ : v = lam y * (u-y)
  base : 2-σ ≤ B₀
  legs : σ < 1+q l-D x y
  triangle : B₀*(1-y-eps C) < 1
  diameter : B₀ < Real.sqrt 2

theorem BottomExact.toBottomConfiguration {C : Square} {x y l u v B₀ σ : ℝ}
    (p : BottomExact C x y l u v B₀ σ) : BottomConfiguration C x y l u v B₀ σ := by
  have hN : 0 < N x := div_pos (mul_pos (by norm_num) p.hx) (by linarith [p.hx])
  have hN' : 0 < N y := div_pos (mul_pos (by norm_num) p.hy) (by linarith [p.hy])
  have hL : 0 < lam x := by
    unfold lam
    exact div_pos (mul_pos (by norm_num) p.hx) (by nlinarith [p.hx, p.hx'])
  have hD : 0 < D x y := add_pos hN (mul_pos hL hN')
  have hq : q l ≤ 1 := by
    unfold q
    apply (div_le_iff₀ (by linarith [p.hl'] : 0 < 2-l)).mpr
    linarith only [p.hl']
  have hB : 0 ≤ B₀ := by linarith only [p.base, p.legs, hD, hq]
  have hY := (domain p.hx p.hx' p.hy p.hy' p.cap).1
  obtain ⟨legs, triangle⟩ := bottom_exact_bounds p.hy hY hB p.legs p.triangle
  exact ⟨p.width, p.hx, p.hx', p.hy, p.hy', p.cap, p.hl, p.hl',
    p.origin, p.left, p.right, p.top, p.meet, p.line₁, p.line₂,
    p.base, legs, triangle, p.diameter⟩

theorem bottom_exact (C : Square) (x y l u v B₀ σ : ℝ) :
    ¬ BottomExact C x y l u v B₀ σ := by
  intro p
  exact bottom_obstruction C x y l u v B₀ σ p.toBottomConfiguration

end SixCover
