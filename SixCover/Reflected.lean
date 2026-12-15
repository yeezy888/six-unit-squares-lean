import SixCover.First

/-!
In the reflected case of section 8 the two straight lines cross strictly
inside the open wedge. Coverage forces this point into the centre square.
-/

noncomputable section
namespace SixCover

/-- Explicit position of the crossing and its incidence with both lines. -/
theorem reflected_crossing {a z : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hz : 0 < z) (hz' : z < 1)
    (cap : N z < min rho (min (delta a) ((1-a)^2/(2*a)))) :
    0 < Y a z ∧ Y a z < X a z ∧ X a z < 1 ∧
    Y a z = lam a * (X a z-1+a) ∧ Y a z = lam z * (X a z-z) := by
  obtain ⟨hz₁, hza, _, _, _, hv, _, _, _⟩ := domain ha ha' hz hz' cap
  have hd : 0 < 1-a^2 := by nlinarith
  have hd' : 0 < 1-z^2 := by nlinarith
  have hg : 0 < a-z := sub_pos.mpr hza
  have hj : 0 < 1+a*z := by positivity
  have hA : Y a z = lam a * (X a z-1+a) := by
    unfold X H lam
    field_simp
    ring
  have hZ : Y a z = lam z * (X a z-z) := by
    unfold X H lam Y
    field_simp
    ring
  have hpos : 0 < lam z := div_pos (by positivity) hd'
  have hlow : lam z < 1 := by
    unfold lam
    apply (div_lt_iff₀ hd').mpr
    nlinarith only [hz, hz₁]
  have hlt : lam z < lam a := by
    unfold lam
    apply (div_lt_div_iff₀ hd' hd).mpr
    linarith only [mul_pos hg hj]
  have hx : 0 < X a z := by
    have hH : 0 < H a := div_pos hd (by positivity)
    exact add_pos (sub_pos.mpr ha') (mul_pos hH hv)
  have hvx : Y a z < X a z := by
    linarith only [hZ, mul_lt_mul_of_pos_right hlow hx, mul_pos hpos hz]
  have hx' : X a z < 1 := by
    have hN : N z = lam z*(1-z) := by
      unfold N lam
      field_simp
      ring
    have hD : delta a = lam a*a := by
      unfold delta lam
      ring
    have hgap : N z < delta a := (lt_min_iff.mp (lt_min_iff.mp cap).2).1
    by_contra! h
    linarith only [hN, hD, hgap, hA, hZ,
      mul_le_mul_of_nonneg_right hlt.le (sub_nonneg.mpr h)]
  exact ⟨hv, hvx, hx', hA, hZ⟩

/-- Initial geometric data after reflection, with the two open half-planes
and C covering the wedge. No incidence at the crossing is assumed. -/
structure UpperCase (C : Square) (a z l r u d Δ S₁ S₂ B₀ J : ℝ) : Prop where
  width : C.w < 1
  ha : 0 < a
  ha' : a < 1
  hz : 0 < z
  hz' : z < 21/80
  cap : N z < min rho (min (delta a) ((1-a)^2/(2*a)))
  hΔ : 0 ≤ Δ
  hΔ' : Δ < delta z
  hl : 1-a < l
  hl' : 2*z < l
  hr : 0 < r
  hr' : r ≤ 1
  hu : 1-z ≤ u
  origin : C.Contains 0 0
  left : C.Contains (-r) 0
  right : C.Contains l 0
  top : C.Contains 0 u
  down : C.Contains 0 (-d)
  cover : ∀ u v : ℝ, 0 < v → v < u → u < 1 →
    v < lam a*(u-1+a) ∨ lam z*(u-z) < v ∨ C.Contains u v
  short : S₁ < 1-D a z
  bound : Δ < 1-r → S₂ < max (q Δ+q r) (q (Δ+q r))
  base : 2-(S₁+S₂) ≤ B₀
  error : J ≤ E z
  triangle : B₀*(1-d-J) < 1
  diameter : B₀ < Real.sqrt 2

theorem UpperCase.toFirstCase {C : Square} {a z l r u d Δ S₁ S₂ B₀ J : ℝ}
    (p : UpperCase C a z l r u d Δ S₁ S₂ B₀ J) :
    FirstCase C a z l r u d Δ S₁ S₂ B₀ J (X a z) (Y a z) := by
  have hz1 : z < 1 := by linarith only [p.hz']
  obtain ⟨hv, hvx, hx, hA, hZ⟩ := reflected_crossing p.ha p.ha' p.hz hz1 p.cap
  have hmeet : C.Contains (X a z) (Y a z) := by
    rcases p.cover _ _ hv hvx hx with h|h|h
    · exact (h.ne hA).elim
    · exact (h.ne hZ.symm).elim
    · exact h
  exact ⟨p.width, p.ha, p.ha', p.hz, p.hz', p.cap, p.hΔ, p.hΔ', p.hl, p.hl',
    p.hr, p.hr', p.hu, p.origin, p.left, p.right, p.top, p.down, hmeet, hA, hZ,
    p.short, p.bound, p.base, p.error, p.triangle, p.diameter⟩

theorem upper_case (C : Square) (a z l r u d Δ S₁ S₂ B₀ J : ℝ) :
    ¬ UpperCase C a z l r u d Δ S₁ S₂ B₀ J := by
  intro p
  exact first_obstruction C a z l r u d Δ S₁ S₂ B₀ J (X a z) (Y a z) p.toFirstCase

end SixCover
