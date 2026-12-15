import SixCover.Basic

/-!
Section 8.2. An exact comparison under a change of the horizontal parameter.

The inputs to the transfer theorem are scalar estimates, not a geometric cover.
In particular the lower bound on the sum of bottom lengths and the upper bound
before the change must be proved separately from the covering configuration.
-/

noncomputable section
namespace SixCover.Change

variable {a β x h Δ l σ : ℝ}

theorem lam_pos (hx : 0 < x) (hx' : x < 1) : 0 < lam x := by
  unfold lam
  exact div_pos (by positivity) (by nlinarith)

theorem lam_mono (hb : 0 < β) (hbx : β ≤ x) (hx : x < 1) : lam β ≤ lam x := by
  have hx0 := hb.trans_le hbx
  unfold lam
  rw [div_le_div_iff₀ (by nlinarith : 0 < 1-β^2) (by nlinarith : 0 < 1-x^2)]
  linarith only [mul_nonneg (sub_nonneg.mpr hbx) (show 0 ≤ 1+β*x by positivity)]

/-- Factoring the deficit isolates the term depending on h. -/
theorem factor (hx : 0 < x) (hx' : x < 1) (h : ℝ) :
    1 - D x h = lam x * ((1-x)^2/(2*x) - N h) := by
  have ht : 0 < 1-x^2 := by nlinarith
  unfold D lam
  conv_lhs => unfold N
  -- Keep N(h) opaque: no hypothesis on h is required for this identity.
  rw [show 2*h/(1+h) = N h by rfl]
  field_simp
  ring

/-- Equation (c:transfer). The loss is independent of h. -/
theorem identity (hb : 0 < β) (hbx : β ≤ x) (hx : x < 1) (h : ℝ) :
    lam β / lam x * (1 - D x h) =
      1 - D β h - (x-β)*(1-β*x)/(x*(1-β^2)) := by
  have hx0 := hb.trans_le hbx
  have hb1 := hbx.trans_lt hx
  have hl := lam_pos hx0 hx
  rw [factor hx0 hx, factor hb hb1, ← mul_assoc, div_mul_cancel₀ _ hl.ne']
  have ht : 0 < 1-β^2 := by nlinarith
  unfold lam
  field_simp
  ring

theorem loss_bound (hb : 0 < β) (hbx : β ≤ x) (hx : x < 1) :
    (x-β)*(1-β*x)/(x*(1-β^2)) ≤ (x-β)/β := by
  have hx0 := hb.trans_le hbx
  have ht : 0 < 1-β^2 := by nlinarith
  rw [div_le_div_iff₀ (mul_pos hx0 ht) hb]
  linarith only [sq_nonneg (x-β)]

/-- Move the upper bound to x. No smallness assumption on Δ beyond the two
stated estimates is needed, and Δ = 0 is allowed. -/
theorem transfer (hb : 0 < β) (hbx : β ≤ x) (hx : x < 1)
    (hd : 0 ≤ Δ) (hmove : (x-β)/β ≤ 128/49*Δ)
    (hgain : σ < g a + 1 - D β h - 11/4*Δ) (hσ : g a < σ) :
    D x h < 1 ∧ σ < g a + 1 - D x h := by
  have hl := lam_pos hb (hbx.trans_lt hx)
  have hr := lam_pos (hb.trans_le hbx) hx
  have hm := lam_mono hb hbx hx
  have hr0 := div_pos hl hr
  have hr1 : lam β / lam x ≤ 1 := (div_le_one hr).mpr hm
  have hs : σ - g a < lam β / lam x * (1 - D x h) := by
    rw [identity hb hbx hx h]
    linarith only [loss_bound hb hbx hx, hd, hmove, hgain]
  have hp : 0 < 1 - D x h :=
    pos_of_mul_pos_right (lt_trans (sub_pos.mpr hσ) hs) hr0.le
  exact ⟨by linarith only [hp], by
    linarith only [hs, mul_le_mul_of_nonneg_right hr1 hp.le]⟩

/-- The last comparison in the proof, using the actual left extension l. -/
theorem transfer_left (hb : 0 < β) (hbx : β ≤ x) (hx : x < 1)
    (hd : 0 ≤ Δ) (hmove : (x-β)/β ≤ 128/49*Δ)
    (hgain : σ < g a + 1 - D β h - 11/4*Δ) (hσ : g a < σ)
    (ha : 0 < a) (hla : 1-a < l) (hl : l ≤ 1) :
    D x h < 1 ∧ σ < q l + 1 - D x h := by
  have hq : g a < q l := by
    unfold g q
    rw [div_lt_div_iff₀ (by positivity : 0 < 1+a) (by linarith : 0 < 2-l)]
    linarith only [hla]
  have ht := transfer hb hbx hx hd hmove hgain hσ
  exact ⟨ht.1, by linarith only [hq, ht.2]⟩

/-- Bound the coefficient of the convex combination in terms of Δ. -/
lemma alpha_bound {α : ℝ} (hh : 0 < h) (hh' : h < 2/5)
    (hd : 0 ≤ Δ) (ha : α = lam h * Δ / (1-h+h*lam h+lam h*Δ)) :
    0 ≤ α ∧ α ≤ 8/7 * (lam h * Δ) := by
  have hl := lam_pos hh (by linarith)
  have hlow : 2*h ≤ lam h := by
    unfold lam
    rw [le_div_iff₀ (by nlinarith : 0 < 1-h^2)]
    linarith only [mul_nonneg hh.le (sq_nonneg h)]
  have hden : 7/8 ≤ 1-h+h*lam h+lam h*Δ := by
    linarith only [mul_le_mul_of_nonneg_left hlow hh.le, sq_nonneg (h-1/4),
      mul_nonneg hl.le hd]
  have hp : 0 < 1-h+h*lam h+lam h*Δ := by linarith only [hden]
  rw [ha]
  refine ⟨div_nonneg (mul_nonneg hl.le hd) hp.le, ?_⟩
  apply (div_le_iff₀ hp).mpr
  linarith only [mul_le_mul_of_nonneg_left hden (mul_nonneg hl.le hd)]

/-- Section 8.2, equation (c:change). The displacement premise hs is the
estimate obtained from the two intersection points on the segment in C. -/
theorem move_bound {α : ℝ} (hb : 0 < β) (hbx : β ≤ x)
    (hh : 0 < h) (hh' : h < 2/5) (hd : 0 ≤ Δ) (hd' : Δ < 3/40)
    (hbg : β < g h) (hm : lam h * (1-h-Δ) < β*lam β)
    (ha : α = lam h * Δ / (1-h+h*lam h+lam h*Δ))
    (hs : x-β ≤ α*(1-β+(1-h)/lam β)) : (x-β)/β ≤ 128/49*Δ := by
  have hgb := hbg
  unfold g at hgb
  rw [lt_div_iff₀ (by positivity : 0 < 1+h)] at hgb
  have hb1 : β < 1 := by linarith only [hgb, hh, mul_pos hb hh]
  have hl := lam_pos hb hb1
  have hlh := lam_pos hh (by linarith)
  have hbl : (1-β)*lam β < 1-h := by
    have heq : (1-β)*lam β = 2*β/(1+β) := by
      have ht : 0 < 1-β^2 := by nlinarith only [hb,hb1]
      unfold lam
      field_simp
      ring
    rw [heq, div_lt_iff₀ (by positivity : 0 < 1+β)]
    linarith only [hgb]
  have hpos : 0 < 1-h := by linarith
  have hden : 7/8*(1-h) ≤ 1-h-Δ := by linarith only [hh',hd']
  obtain ⟨ha0,ha1⟩ := alpha_bound hh hh' hd ha
  have hdisp : (x-β)*lam β ≤ 16/7*(lam h*Δ)*(1-h) := by
    have h₁ := mul_le_mul_of_nonneg_right hs hl.le
    have hid : (1-β+(1-h)/lam β)*lam β = (1-β)*lam β + (1-h) := by
      rw [add_mul, div_mul_cancel₀ _ hl.ne']
    rw [mul_assoc α, hid] at h₁
    linarith only [h₁, mul_le_mul_of_nonneg_left hbl.le ha0,
      mul_le_mul_of_nonneg_right ha1 hpos.le]
  have hlo : lam h * (7/8*(1-h)) ≤ β*lam β :=
    (mul_le_mul_of_nonneg_left hden hlh.le).trans hm.le
  rw [div_le_iff₀ hb]
  apply le_of_mul_le_mul_left _ (mul_pos hlh hpos)
  linarith only [mul_le_mul_of_nonneg_left hlo (sub_nonneg.mpr hbx),
    mul_le_mul_of_nonneg_left hdisp hb.le]

variable {z S₁ S₂ : ℝ}

/-- The reserve in the left corner estimate, proved using rational bounds
rather than a square root. In this file we write t * lam t for δ(t). -/
theorem reserve (ha : 0 < a) (ha' : a < 1) (hz : 0 < z) (hz' : z < 9/50)
    (hza : N z < a * lam a) (hd : Δ < z * lam z) :
    15/4 * Δ < lam a * N z := by
  have hta : 0 < 1-a^2 := by nlinarith
  have htz : 0 < 1-z^2 := by nlinarith
  have hp : 0 < 1+2*z := by positivity
  have hza' : z < a^2*(1+2*z) := by
    unfold N lam at hza
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity : 0 < 1+z) hta] at hza
    linarith only [hza]
  have hsq : (2.7*z)^2 < (a*(1+2*z))^2 := by
    linarith only [mul_lt_mul_of_pos_right hza' hp,
      mul_lt_mul_of_pos_right (show 2.7^2*z < 1+2*z by linarith) hz]
  have hlin := (sq_lt_sq₀ (by positivity : 0 ≤ 2.7*z) (by positivity : 0 ≤ a*(1+2*z))).mp hsq
  have hm : 15*z*(1-a^2) < 8*a*(1-z) := by
    apply lt_of_mul_lt_mul_right _ hp.le
    linarith only [mul_lt_mul_of_pos_left hza' hz,
      mul_lt_mul_of_pos_right hlin (show 0 < 1-z by linarith),
      mul_lt_mul_of_pos_right hz' hz,hz]
  have hres : 15/4 * (z * lam z) < lam a * N z := by
    unfold lam N
    field_simp
    linarith only [mul_lt_mul_of_pos_right hm (show 0 < 1+z by positivity)]
  linarith only [hres, hd]

theorem g_lt_one (hh : 0 < h) : g h < 1 := by
  unfold g
  rw [div_lt_iff₀ (by positivity : 0 < 1+h)]
  linarith

/-- Section 8.2, equation (c:gain), before changing the parameter β. -/
theorem gain (hb : 0 < β) (hh : 0 < h) (hh' : h < 2/5)
    (hd : 0 ≤ Δ) (hbg : β < g h) (hre : 15/4*Δ ≤ lam a * N z)
    (hS₁ : S₁ < g a - lam a * N z)
    (hS₂ : S₂ < g β - lam β * (lam h*(1-h-Δ))) :
    S₁+S₂ < g a + 1 - D β h - 11/4*Δ := by
  have hgl := hb.trans hbg
  have hg1 := g_lt_one hh
  have ht : 0 < 1-h^2 := by nlinarith
  have hgt : 0 < 1-(g h)^2 := by nlinarith
  have hprod : lam (g h)*lam h = 1 := by
    unfold lam
    rw [div_mul_div_comm, div_eq_iff (mul_pos hgt ht).ne']
    unfold g
    field_simp
    ring
  have hprod' := mul_le_mul_of_nonneg_right (lam_mono hb hbg.le hg1)
    (lam_pos hh (by linarith)).le
  rw [hprod] at hprod'
  have hN : (1-h)*lam h = N h := by
    unfold lam N
    field_simp
    ring
  have hgβ : g β = 1-N β := by
    unfold g N
    field_simp
    ring
  unfold D
  linarith only [hS₁,hS₂,hre,hgβ,mul_le_mul_of_nonneg_right hprod' hd,
    congrArg (fun v : ℝ => lam β*v) hN]

end SixCover.Change
