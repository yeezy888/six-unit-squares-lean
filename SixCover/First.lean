import SixCover.Bottom

/-!
The upper-reach case of section 8. Coordinates of the five points in C
are reflected, but l and r denote the original left and right reaches.
-/
noncomputable section
namespace SixCover

/-- The right margin implied by the triangle in the central square. -/
theorem right_margin {z l r u Δ : ℝ} (hz : 0 < z) (hz' : z < 21/80)
    (hr : 0 < r) (hl : 2*z < l) (hu : 1-z ≤ u)
    (area : (l+r)*u < 1) (hΔ : Δ < delta z) :
    1-r > 2*z-z/(1-z) ∧ 2*z-z/(1-z) > delta z ∧ 1-r > Δ := by
  have hd : 0 < 1-z := by linarith
  have hd' : 0 < 1-z^2 := by nlinarith
  have h₁ : 2*z-z/(1-z) < 1-r := by
    have hm := mul_le_mul_of_nonneg_left hu (show 0 ≤ l+r by linarith)
    have hi := mul_lt_mul_of_pos_right hl hd
    have hp : 2*z-1+r < z/(1-z) := by
      apply (lt_div_iff₀ hd).mpr
      linarith only [hm, hi, area]
    linarith only [hp]
  have h₂ : delta z < 2*z-z/(1-z) := by
    have ht : 0 < 1-3*z-2*z^2 := by nlinarith
    have hi : z/(1-z)*(1-z^2) = z*(1+z) := by
      rw [show 1-z^2 = (1-z)*(1+z) by ring, ← mul_assoc, div_mul_cancel₀ _ hd.ne']
    unfold delta
    apply (div_lt_iff₀ hd').mpr
    linarith only [hi, mul_pos hz ht]
  exact ⟨h₁, h₂, hΔ.trans (h₂.trans h₁)⟩

namespace First

lemma q_increasing {s t : ℝ} (hst : s < t) (ht : t < 2) : q s < q t := by
  unfold q
  apply (div_lt_div_iff₀ (by linarith : 0 < 2-s) (by linarith : 0 < 2-t)).mpr
  linarith only [hst]

lemma q_delta {z : ℝ} (hz : 0 < z) (hz' : z < 21/80) :
    delta z < 3/20 ∧ q (delta z) = K z := by
  have hd : 0 < 1-z^2 := by nlinarith
  have hk : 0 < 1-2*z^2 := by nlinarith
  have h₁ : delta z < 3/20 := by
    unfold delta
    apply (div_lt_iff₀ hd).mpr
    nlinarith
  have h₂ : 0 < 2-delta z := by linarith
  refine ⟨h₁, ?_⟩
  unfold q K
  apply (div_eq_div_iff h₂.ne' hk.ne').mpr
  unfold delta
  field_simp
  ring

lemma q_combine {Δ R : ℝ} (hΔ : 0 ≤ Δ) (hΔ' : Δ < 3/20)
    (hR : 0 ≤ R) (hR' : R < g Δ) : q (Δ+R) ≤ q Δ + R := by
  have hg : g Δ ≤ 1 := by
    unfold g
    apply (div_le_iff₀ (by positivity : 0 < 1+Δ)).mpr
    linarith only [hΔ]
  have hd : 0 < 2-Δ := by linarith
  have he : 0 < 2-(Δ+R) := by linarith
  have hp : 2 ≤ (2-Δ)*(2-(Δ+R)) := by
    unfold g at hR'
    have ht := (lt_div_iff₀ (by positivity : 0 < 1+Δ)).mp hR'
    have hpos : 0 ≤ 1-4*Δ+Δ^2 := by nlinarith
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < 1+Δ)).mp
    linarith only [mul_nonneg hΔ hpos, mul_lt_mul_of_pos_left ht hd]
  apply sub_le_iff_le_add'.mp
  unfold q
  rw [div_sub_div _ _ he.ne' hd.ne']
  apply (div_le_iff₀ (mul_pos he hd)).mpr
  linarith only [mul_le_mul_of_nonneg_left hp hR]

end First

/-- The right-side estimate gives a single upper bound for the lower leg. -/
theorem right_leg {z Δ r S₂ : ℝ} (hz : 0 < z) (hz' : z < 21/80)
    (hd : 0 ≤ Δ) (hd' : Δ < delta z) (hr : 0 < r) (hm : Δ < 1-r)
    (hb : S₂ < max (q Δ+q r) (q (Δ+q r))) : S₂ < q r + K z := by
  obtain ⟨h₁, h₂⟩ := First.q_delta hz hz'
  have h₃ := First.q_increasing hd' (by linarith)
  rw [h₂] at h₃
  have hR : 0 ≤ q r := div_nonneg hr.le (by linarith)
  have hR' : q r < g Δ := by
    have hi : r < 1-Δ := by linarith
    have hh := First.q_increasing hi (by linarith)
    have he : q (1-Δ) = g Δ := by
      unfold q g
      rw [show 2-(1-Δ) = 1+Δ by ring]
    rwa [he] at hh
  have hq := First.q_combine hd (hd'.trans h₁) hR hR'
  rw [max_eq_left hq] at hb
  linarith only [hb, h₃]

namespace First

lemma strip_between {a w x y z : ℝ} (h : a ≤ x) (h' : x ≤ a+w)
    (k : a ≤ y) (k' : y ≤ a+w)
    (hs : x ≤ z ∧ z ≤ y ∨ y ≤ z ∧ z ≤ x) : a ≤ z ∧ z ≤ a+w := by
  rcases hs with h₁|h₁
  · exact ⟨h.trans h₁.1, h₁.2.trans k'⟩
  · exact ⟨k.trans h₁.1, h₁.2.trans h'⟩

lemma right_axis {C : Square} {l x : ℝ} (ho : C.Contains 0 0) (hl : C.Contains l 0)
    (hx : 0 ≤ x) (hx' : x ≤ l) : C.Contains x 0 := by
  have hc := C.hc
  have hs := C.hs
  unfold Square.Contains Inside at *
  simp only [mul_zero, add_zero] at ho hl ⊢
  have h₁ : C.a ≤ C.c*x ∧ C.c*x ≤ C.a+C.w :=
    strip_between ho.1 ho.2.1 hl.1 hl.2.1
      (Or.inl ⟨mul_nonneg hc hx, mul_le_mul_of_nonneg_left hx' hc⟩)
  have h₂ : C.b ≤ -C.s*x ∧ -C.s*x ≤ C.b+C.w :=
    strip_between ho.2.2.1 ho.2.2.2 hl.2.2.1 hl.2.2.2
      (Or.inr ⟨by linarith only [mul_le_mul_of_nonneg_left hx' hs],
               by linarith only [mul_nonneg hs hx]⟩)
  exact ⟨h₁.1, h₁.2, h₂⟩

lemma upper_axis {C : Square} {u y : ℝ} (ho : C.Contains 0 0) (hu : C.Contains 0 u)
    (hy : 0 ≤ y) (hy' : y ≤ u) : C.Contains 0 y := by
  have hc := C.hc
  have hs := C.hs
  unfold Square.Contains Inside at *
  simp only [mul_zero, add_zero, zero_add] at ho hu ⊢
  have h₁ : C.a ≤ C.s*y ∧ C.s*y ≤ C.a+C.w :=
    strip_between ho.1 ho.2.1 hu.1 hu.2.1
      (Or.inl ⟨mul_nonneg hs hy, mul_le_mul_of_nonneg_left hy' hs⟩)
  have h₂ : C.b ≤ C.c*y ∧ C.c*y ≤ C.b+C.w :=
    strip_between ho.2.2.1 ho.2.2.2 hu.2.2.1 hu.2.2.2
      (Or.inl ⟨mul_nonneg hc hy, mul_le_mul_of_nonneg_left hy' hc⟩)
  exact ⟨h₁.1, h₁.2, h₂⟩

lemma vertical_chord {C : Square} {u d : ℝ} (hw : C.w < 1)
    (hu : C.Contains 0 u) (hd : C.Contains 0 (-d)) :
    u+d < 1+eps C := by
  have h := Projection.widths hw hu hd
  have hc := C.hc
  have hs := C.hs
  have hcs := C.hcs
  have hp : 0 < max C.c C.s := by
    nlinarith only [le_max_left C.c C.s, le_max_right C.c C.s, hc, hs, hcs]
  unfold eps
  rw [add_sub_cancel, lt_div_iff₀ hp]
  rcases le_total C.c C.s with h'|h'
  · rw [max_eq_right h']
    linarith only [h.1]
  · rw [max_eq_left h']
    linarith only [h.2]

end First

/-- Initial data for the first case, in the original leg notation. The square C and
the meeting point (U,V) have already been reflected across the vertical axis. -/
structure FirstCase (C : Square) (a z l r u d Δ S₁ S₂ B₀ J U V : ℝ) : Prop where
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
  meet : C.Contains U V
  line₁ : V = lam a * (U-1+a)
  line₂ : V = lam z * (U-z)
  short : S₁ < 1-D a z
  bound : Δ < 1-r → S₂ < max (q Δ+q r) (q (Δ+q r))
  base : 2-(S₁+S₂) ≤ B₀
  error : J ≤ E z
  triangle : B₀*(1-d-J) < 1
  diameter : B₀ < Real.sqrt 2

theorem FirstCase.toBottomConfiguration {C : Square} {a z l r u d Δ S₁ S₂ B₀ J U V : ℝ}
    (p : FirstCase C a z l r u d Δ S₁ S₂ B₀ J U V) :
    BottomConfiguration C a z r U V B₀ (S₁+S₂) := by
  have hz1 : z < 1 := by linarith only [p.hz']
  have hl : 0 < l := by linarith only [p.hz, p.hl']
  have hu : 0 < u := by linarith only [p.hu, hz1]
  have harea : (l+r)*u < 1 := by
    have hright : C.Contains (1-(1-l)) 0 := by simpa using p.right
    have htop : C.Contains 0 (1-(1-u)) := by simpa using p.top
    have ht := Projection.area C.hc C.hs C.hcs p.width (by linarith : 1-l < 1)
      (by linarith : 1-u < 1) p.hr p.left hright htop
    linarith only [ht]
  have hM := (right_margin p.hz p.hz' p.hr p.hl' p.hu harea p.hΔ').2.2
  have hR := right_leg p.hz p.hz' p.hΔ p.hΔ' p.hr hM (p.bound hM)
  have hleg : S₁+S₂ < 1+q r+K z-D a z := by linarith only [p.short, hR]
  have htop := First.upper_axis p.origin p.top (sub_nonneg.mpr hz1.le) p.hu
  have hright := First.right_axis p.origin p.right (sub_nonneg.mpr p.ha'.le) p.hl.le
  have hd := First.vertical_chord p.width p.top p.down
  have hT : B₀*(1-eps C-z-E z) < 1 := by
    have hq : q r ≤ 1 := by
      unfold q
      exact (div_le_iff₀ (by linarith [p.hr'] : 0 < 2-r)).mpr (by linarith [p.hr'])
    have hB : 0 ≤ B₀ := by
      by_contra! h
      have ht := (domain p.ha p.ha' p.hz hz1 p.cap).1
      have ha := p.ha
      have ha' := p.ha'
      have h₂ : z < a := (domain p.ha p.ha' p.hz hz1 p.cap).2.1
      have h₃ : 0 < lam a := by
        unfold lam
        exact div_pos (by positivity) (by nlinarith)
      have h₄ : 0 < N z := div_pos (mul_pos (by norm_num) p.hz) (by linarith [p.hz])
      have h₅ : z < N a := by
        unfold N
        apply (lt_div_iff₀ (by linarith : 0 < 1+a)).mpr
        nlinarith only [h₂, mul_pos p.hz (sub_pos.mpr ha')]
      have h₆ : K z < z := by
        unfold K
        have hz := p.hz
        apply (div_lt_iff₀ (by nlinarith : 0 < 1-2*z^2)).mpr
        have hi : 0 < 1-z-2*z^2 := by nlinarith
        linarith only [mul_pos hi hz]
      unfold D at hleg
      linarith only [p.base, hq, hleg, mul_pos h₃ h₄, h₅, h₆, h]
    have ht : 1-eps C-z-E z ≤ 1-d-J := by linarith only [hd, p.hu, p.error]
    linarith only [p.triangle, mul_le_mul_of_nonneg_left ht hB]
  exact ⟨p.width, p.ha, p.ha', p.hz, hz1, p.cap, p.hr, p.hr', p.origin,
    p.left, hright, htop, p.meet, p.line₁, p.line₂, p.base, hleg, hT, p.diameter⟩

theorem first_obstruction (C : Square) (a z l r u d Δ S₁ S₂ B₀ J U V : ℝ) :
    ¬ FirstCase C a z l r u d Δ S₁ S₂ B₀ J U V := by
  intro p
  exact bottom_obstruction C a z r U V B₀ (S₁+S₂) p.toBottomConfiguration

end SixCover
