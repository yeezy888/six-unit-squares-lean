import SixCover.Basic

/-!
Section 9.2, the case y ≤ 1/32 and m ≥ 2/5.

Use the half-angle a = e/m. The two projected lengths are bounded separately.
Rather than importing an abstract convexity theorem, we clear denominators in
affine majorants for both terms and certify the cubics on the two intervals.
-/
noncomputable section
namespace SixCover

set_option maxHeartbeats 800000

namespace SmallBig

variable {x y m l e a t : ℝ}

/-- Half-angle identities, with bounds a little wider than the actual range. -/
lemma half_angle (p : Params x y m l e) (hm : 2/5 ≤ m) :
    ∃ a : ℝ, 0.19 ≤ a ∧ a ≤ 5/12 ∧ a*m = e ∧ m*(1-a^2) = 2*a := by
  have hm0 : 0 < m := by linarith
  let a := e / m
  have ha : 0 ≤ a := div_nonneg p.e0 hm0.le
  have he : a*m = e := div_mul_cancel₀ e hm0.ne'
  have hs : m*(1-a^2) = 2*a := by
    apply mul_right_cancel₀ hm0.ne'
    have h := p.ee
    rw [← he] at h
    linarith only [h]
  have lo : 0.19 ≤ a := by
    by_contra! h
    have ht : 0.96 < 1-a^2 := by nlinarith
    linarith only [mul_lt_mul_of_pos_left ht hm0, hm, hs, h]
  have hi : a ≤ 5/12 := by
    have ht : 0 ≤ 1-a^2 := by
      by_contra! h
      linarith only [mul_neg_of_pos_of_neg hm0 h, hs, ha]
    have ht' := mul_le_mul_of_nonneg_right p.m1 ht
    nlinarith only [ht',hs,ha]
  exact ⟨a,lo,hi,he,hs⟩

lemma errors (p : Params x y m l e) (hy : y ≤ 1/32) :
    K y < 0.001 ∧ E y < 0.000002 := by
  have y0 := p.y0
  have ky : K y ≤ 1/1022 := by
    unfold K
    rw [div_le_iff₀ (by nlinarith : 0 < 1-2*y^2)]
    nlinarith only [y0,hy]
  have ky0 : 0 ≤ K y := div_nonneg (sq_nonneg _) (by nlinarith only [y0,hy])
  refine ⟨by linarith, ?_⟩
  unfold E
  rw [div_lt_iff₀ (by nlinarith only [ky0,ky] : 0 < 1-K y^2)]
  nlinarith only [ky0,ky]

lemma D_lower (p : Params x y m l e) : 1 - q (1-x) ≤ D x y := by
  have hx := p.x0
  have hy := p.y0
  have h1 := p.x1
  have h : 1 - q (1-x) = N x := by
    unfold q N
    rw [show 2 - (1-x) = 1+x by ring]
    field_simp
    ring
  rw [h, D]
  have ht : 0 < 1-x^2 := by nlinarith
  unfold lam N
  exact le_add_of_nonneg_right (by positivity)

lemma first_length (hy : y ≤ 1/32) (ha : 0.19 ≤ a) (ha' : a ≤ 5/12)
    (he : a*m = e) (hs : m*(1-a^2) = 2*a) (ht : m*t < e+y) :
    64*a*t < 63*a^2+1 := by
  have hu : 0 < 1-a^2 := by nlinarith
  have h : m*t < a*m+1/32 := by linarith only [hy, ht, he]
  linarith only [mul_lt_mul_of_pos_right h hu, congrArg (fun v : ℝ => v*t) hs,
    congrArg (fun v : ℝ => a*v) hs]

lemma second_length (hy : y ≤ 1/32) (ha : 0.19 ≤ a) (ha' : a ≤ 5/12)
    (hm : 0 ≤ m) (he : a*m = e) (hs : m*(1-a^2) = 2*a)
    (ht : t + m*(1-y) < 1+e) : 16*(1-a^2)*t < 16*(1-a)^2+a := by
  have hu : 0 < 1-a^2 := by nlinarith
  have h : t + m*(1 - 1/32) < 1+a*m := by
    linarith only [ht, he, mul_le_mul_of_nonneg_left hy hm]
  linarith only [mul_lt_mul_of_pos_right h hu, hs, congrArg (fun v : ℝ => a*v) hs]

/-- Compare q(t) with a proposed upper bound v via an estimate A*t < B. -/
lemma q_cap {A B v : ℝ} (ht : t ≤ 1) (ha : 0 < A) (hv : 0 < 1+v)
    (hub : A*t < B) (h : (1+v)*B < 2*v*A) : q t < v := by
  unfold q
  rw [div_lt_iff₀ (by linarith : 0 < 2-t)]
  apply lt_of_mul_lt_mul_left _ ha.le
  linarith only [h, mul_lt_mul_of_pos_left hub hv]

/-- On the first interval, both upper bounds are within 0.0002 of their values
at a = 0.34. Multiplying the interval polynomial by a or by (1-a) is enough
to check the cubic remainders with rational coefficients. -/
lemma lower_piece {u v : ℝ} (ha : 0.19 ≤ a) (ha' : a ≤ 0.34)
    (hu : u ≤ 1) (hv : v ≤ 1) (h₁ : 64*a*u < 63*a^2+1)
    (h₂ : 16*(1-a^2)*v < 16*(1-a)^2+a) :
    q u + q v < 0.2352 + 0.3484 - 0.683*(a-0.34) := by
  have h₀ : 0 ≤ (a-0.19)*(0.34-a) :=
    mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr ha')
  have hq : q u < 0.2352 + 0.53*(a-0.34) := by
    apply q_cap hu (by linarith) (by linarith) h₁
    linarith only [ha, h₀, mul_nonneg (show 0 ≤ a by linarith) h₀]
  have hr : q v < 0.3484 - 1.213*(a-0.34) := by
    apply q_cap hv (by nlinarith) (by linarith) h₂
    linarith only [ha, h₀, mul_nonneg (show 0 ≤ 1-a by linarith) h₀]
  linarith only [hq,hr]

lemma upper_piece {u v : ℝ} (ha : 0.34 ≤ a) (ha' : a ≤ 5/12)
    (hu : u ≤ 1) (hv : v ≤ 1) (h₁ : 64*a*u < 63*a^2+1)
    (h₂ : 16*(1-a^2)*v < 16*(1-a)^2+a) : q u + q v < 0.2352 + 0.3484 := by
  have h₀ : 0 ≤ (a-0.34)*(5/12-a) :=
    mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr ha')
  have hq : q u < 0.2352 + 0.7*(a-0.34) := by
    apply q_cap hu (by linarith) (by linarith) h₁
    linarith only [ha, h₀, mul_nonneg (show 0 ≤ a by linarith) h₀]
  have hr : q v < 0.3484 - 0.82*(a-0.34) := by
    apply q_cap hv (by nlinarith) (by linarith) h₂
    linarith only [ha, h₀, mul_nonneg (show 0 ≤ 1-a by linarith) h₀]
  linarith only [ha,hq,hr]

/-- The triangle bound is needed only for a ≤ 0.34. -/
lemma triangle_piece (p : Params x y m l e) (hy : y ≤ 1/32)
    (ha : 0.19 ≤ a) (ha' : a ≤ 0.34) (he : a*m = e) (hs : m*(1-a^2) = 2*a) :
    (e+y+E y)/(1-e-y-E y) < 0.414 + 1.96*(a-0.34) := by
  let V := 0.414 + 1.96*(a-0.34)
  have ht : 0 < 1-a^2 := by nlinarith
  have hV : 0 < 1+V := by unfold V; linarith
  have he' : e*(1-a^2) = 2*a^2 := by rw [← he, mul_assoc, hs]; ring
  have h₀ : 0 ≤ (a-0.19)*(0.34-a) :=
    mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr ha')
  have h₁ : (e+y+E y)*(1-a^2) < 2*a^2 + 0.031252*(1-a^2) := by
    have hsum : y+E y < 0.031252 := by linarith only [hy, (errors p hy).2]
    linarith only [he', mul_lt_mul_of_pos_right hsum ht]
  have h₂ : (2*a^2 + 0.031252*(1-a^2))*(1+V) < V*(1-a^2) := by
    unfold V
    linarith only [ha', h₀, mul_nonneg (show 0 ≤ a by linarith) h₀]
  rw [div_lt_iff₀ p.den]
  apply lt_of_mul_lt_mul_right _ ht.le
  change (e+y+E y)*(1-a^2) < V*(1-e-y-E y)*(1-a^2)
  linarith only [h₂, mul_lt_mul_of_pos_right h₁ hV]

/-- One projected length is l, the other is 1-x. Their order is immaterial. -/
lemma exclude_pair {u v : ℝ} (p : Params x y m l e) (hy : y ≤ 1/32)
    (hm : 2/5 ≤ m) (hu : u ≤ 1) (hv : v ≤ 1)
    (h₁ : m*u < e+y) (h₂ : v + m*(1-y) < 1+e)
    (hpair : q u + q v = q (1-x) + q l) : False := by
  obtain ⟨a,ha,ha',he,hs⟩ := half_angle p hm
  have h₃ := first_length hy ha ha' he hs h₁
  have h₄ := second_length hy ha ha' p.m0 he hs h₂
  have hK := (errors p hy).1
  have hD := D_lower p
  rcases le_total a 0.34 with hs'|hs'
  · have hq := lower_piece ha hs' hu hv h₃ h₄
    have ht := triangle_piece p hy ha hs' he hs
    linarith only [hs',hq,ht,hpair,hK,hD,p.tri]
  · have hq := upper_piece hs' ha' hu hv h₃ h₄
    linarith only [hq,hpair,hK,hD,p.gap]

end SmallBig

/-- The large-slope part of the small-y exclusion, valid for both signs. -/
theorem exclude_small_big {x y m l e : ℝ} (p : Params x y m l e)
    (s : Plus x y m l e ∨ Minus x y m l e) (hx : 0.3 < x)
    (hy : y ≤ 1/32) (hm : 2/5 ≤ m) : False := by
  have hx' : 1-x ≤ 1 := by linarith only [hx]
  rcases s with h|h
  · exact SmallBig.exclude_pair p hy hm hx' p.l1 (by linarith only [h.p1]) h.p2 rfl
  · exact SmallBig.exclude_pair p hy hm p.l1 hx' h.n2 p.diag (add_comm _ _)

end SixCover
