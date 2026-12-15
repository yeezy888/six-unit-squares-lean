import SixCover.Change
import SixCover.Intersection
import SixCover.Bottom

/-!
Section 8.2, the case where the upper extent of the central square is below 1-z.

The hypotheses describe the central square, the two bottom corner estimates,
the bottom chord, and the two supporting-line tests for the right corners.
The transfer point, the replacement parameter, and the bound on the sum of the
two bottom corner legs are constructed below.
-/
noncomputable section
namespace SixCover

/-- The supporting-line test is needed only in the open wedge 0 < v < u < 1.
There the other squares are excluded, so one of the two strict tests holds or
the point is covered by C. -/
structure SecondCase (C : Square) (a z h β Δ l d S₁ S₂ B₀ : ℝ) : Prop where
  width : C.w < 1
  ha : 0 < a
  ha' : a < 1
  hz : 0 < z
  hzh : z < h
  hh' : h < 2/5
  hb : 0 < β
  hb' : β < 1
  hd : 0 ≤ Δ
  hd' : Δ < delta z
  first : N z < min rho (delta a)
  second : lam h*(1-h-Δ) < min rho (min (delta β) ((1-β)^2/(2*β)))
  leg₁ : S₁ < g a - lam a*N z
  leg₂ : S₂ < g β - lam β*(lam h*(1-h-Δ))
  hl : 1-a < l
  hl' : l ≤ 1
  origin : C.Contains 0 0
  left : C.Contains (-l) 0
  right : C.Contains (1-β) 0
  top : C.Contains 0 (1-h)
  bottom : C.Contains 0 (-d)
  base : 2-(S₁+S₂) ≤ B₀
  diameter : B₀ < Real.sqrt 2
  triangle : B₀*(1-d) < 1
  cover : ∀ u v : ℝ, 0 < v → v < u → u < 1 →
    v < lam β*(u-1+β) ∨ lam h*(u-h-Δ) < v ∨ C.Contains u v

namespace SecondCase

variable {C : Square} {a z h β Δ l d S₁ S₂ B₀ x : ℝ}
variable (p : SecondCase C a z h β Δ l d S₁ S₂ B₀)
include p

theorem hh : 0 < h := p.hz.trans p.hzh

omit p in
private theorem increasing {s t γ : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t < 2/5)
    (hd : γ ≤ 3/20) :
    lam s*(1-s-γ) ≤ lam t*(1-t-γ) := by
  have ht0 := hs.trans_le hst
  have hst' : s*t < 0.16 := by nlinarith
  have hpos : 0 < (1-t)*(1-s)-γ*(1+s*t) := by
    linarith only [mul_nonneg (show 0 ≤ 0.4-t by linarith) (show 0 ≤ 0.4-s by linarith),
      mul_le_mul_of_nonneg_right hd (show 0 ≤ 1+s*t by positivity),hst',hst,ht]
  unfold lam
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_le_div_iff₀ (by nlinarith : 0 < 1-s^2) (by nlinarith : 0 < 1-t^2)]
  linarith only [mul_nonneg (sub_nonneg.mpr hst) hpos.le]

omit p in
private theorem delta_mono {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t < 1) :
    delta s ≤ delta t := by
  unfold delta
  rw [div_le_div_iff₀ (by nlinarith : 0 < 1-s^2) (by nlinarith : 0 < 1-t^2)]
  nlinarith

omit p in
private theorem g_anti {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : g t ≤ g s := by
  have ht := hs.trans_le hst
  unfold g
  rw [div_le_div_iff₀ (by positivity : 0 < 1+t) (by positivity : 0 < 1+s)]
  linarith only [hst]

theorem small_z : z < 9/50 := by
  by_contra! hz
  have hn : 18/59 ≤ N z := by
    unfold N
    rw [le_div_iff₀ (by linarith : 0 < 1+z)]
    linarith
  have hd : Δ < 3/20 := by
    have hn₁ := (lt_min_iff.mp p.first).1
    have hρ : rho < 0.415 := by
      unfold rho
      nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    have hn₂ := hn₁.trans hρ
    unfold N at hn₂
    rw [div_lt_iff₀ (by linarith : 0 < 1+z)] at hn₂
    have hz1 : z < 21/80 := by linarith
    apply p.hd'.trans
    unfold delta
    rw [div_lt_iff₀ (by nlinarith : 0 < 1-z^2)]
    nlinarith
  have hbnd : 603/2419 ≤ lam h*(1-h-Δ) := by
    apply le_trans _ (increasing (by norm_num : (0:ℝ)<9/50) (hz.trans p.hzh.le) p.hh' hd.le)
    unfold lam
    norm_num
    linarith only [hd]
  have ha : 9/25 < a := by
    by_contra! hn'
    have h₁ := delta_mono p.ha hn' (by norm_num)
    have h₂ := hn.trans_lt (lt_min_iff.mp p.first).2
    have h₃ := h₂.trans_le h₁
    norm_num [delta] at h₃
  have hb : 33/100 < β := by
    by_contra! hn'
    have h₁ := delta_mono p.hb hn' (by norm_num)
    have h₂ := hbnd.trans_lt (lt_min_iff.mp (lt_min_iff.mp p.second).2).1
    have h₃ := h₂.trans_le h₁
    norm_num [delta] at h₃
  have bound₁ := mul_le_mul
    (Change.lam_mono (by norm_num) ha.le p.ha') hn (by norm_num)
    (Change.lam_pos p.ha p.ha').le
  have bound₂ := mul_le_mul
    (Change.lam_mono (by norm_num) hb.le p.hb') hbnd (by norm_num)
    (Change.lam_pos p.hb p.hb').le
  have hsum : S₁+S₂ < g (9/25)-lam (9/25)*(18/59)+g (33/100)-lam (33/100)*(603/2419) := by
    linarith only [p.leg₁,p.leg₂,bound₁,bound₂,g_anti (by norm_num) ha.le,g_anti (by norm_num) hb.le]
  norm_num [g,lam] at hsum
  have hs : Real.sqrt 2 < 1.415 := by
    nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  linarith only [hsum,p.base,p.diameter,hs]

theorem small_delta : Δ < 3/40 := by
  apply p.hd'.trans_le
  exact (delta_mono p.hz p.small_z.le (by norm_num)).trans (by norm_num [delta])

theorem angle : h < β ∧ β < g h := by
  have hp := p.hh
  have hq := p.hh'
  have hd := p.small_delta
  have hden : 0 < 1-h^2 := by nlinarith
  have hM : delta h < lam h*(1-h-Δ) := by
    unfold delta lam
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ hden hden]
    exact (mul_lt_mul_iff_left₀ hden).mpr (by
      linarith only [mul_pos hp (show 0 < 1-2*h-Δ by linarith)])
  have hb := p.hb
  have hb' := p.hb'
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (lt_min_iff.mp p.second).2
  replace h₁ := hM.trans h₁
  replace h₂ := hM.trans h₂
  unfold delta at h₁ h₂
  rw [div_lt_div_iff₀ hden (by nlinarith : 0 < 1-β^2)] at h₁
  rw [div_lt_div_iff₀ hden (by positivity : 0 < 2*β)] at h₂
  refine ⟨by nlinarith only [h₁,hp,hb], ?_⟩
  unfold g
  rw [lt_div_iff₀ (by positivity : 0 < 1+h)]
  have hs : (h*(1+β))^2 < (1-β)^2 := by linarith only [h₂]
  have ht := (sq_lt_sq₀ (by positivity : 0 ≤ h*(1+β)) (by linarith : 0 ≤ 1-β)).mp hs
  linarith only [ht]

/-- The two axial chords of C have length less than 1 + eps C. -/
theorem chords : l+1-β < 1+eps C ∧ 1-h+d < 1+eps C := by
  have h₁ := Projection.widths p.width p.right p.left
  have h₂ := Projection.widths p.width p.left p.right
  have h₃ := Projection.widths p.width p.top p.bottom
  have hp : 0 < max C.c C.s := by
    nlinarith only [C.hcs,C.hc,C.hs,le_max_left C.c C.s,le_max_right C.c C.s]
  have horizontal : (l+1-β)*(max C.c C.s) < 1 := by
    rcases le_total C.c C.s with H|H
    · rw [max_eq_right H]
      linarith only [h₂.2]
    · rw [max_eq_left H]
      linarith only [h₁.1]
  have vertical : (1-h+d)*(max C.c C.s) < 1 := by
    rcases le_total C.c C.s with H|H
    · rw [max_eq_right H]
      linarith only [h₃.1]
    · rw [max_eq_left H]
      linarith only [h₃.2]
  unfold eps
  exact ⟨by linarith only [(lt_div_iff₀ hp).mpr horizontal],
    by linarith only [(lt_div_iff₀ hp).mpr vertical]⟩

omit p in
/-- A direct estimate for the excess of the central square, without
introducing a half-angle. Compare the quadratic in e at e = 13M/20. -/
private theorem small_angle {M m e : ℝ} (hp : 0 < M) (hq : M < 0.27)
    (hm : 0 ≤ m) (he : 0 ≤ e) (he' : e < 0.415) (heq : (1+e)^2 = 1+m^2)
    (hbound : (1+m)*(1-M) < 1+e) : e < 13/20*M := by
  by_contra! hn
  have h₁ : (m*(1-M))^2 < (M+e)^2 := by
    apply (sq_lt_sq₀ (mul_nonneg hm (by linarith : 0 ≤ 1-M)) (by positivity)).mpr
    linarith only [hbound]
  have h₂ : 0 < 2*(1-3*M+M^2)-M*(2-M)*(e+13/20*M) := by
    linarith only [mul_le_mul_of_nonneg_left (show e+13/20*M ≤ 0.6 by linarith)
      (mul_nonneg hp.le (show 0 ≤ 2-M by linarith)),sq_nonneg M,hq]
  have h₃ : 0 < 1.3-4.9*M+0.455*M^2+0.4225*M^3 := by
    linarith only [sq_nonneg (M-0.27),hq,pow_pos hp 3]
  linarith only [h₁,congrArg (fun v : ℝ => v*(1-M)^2) heq,
    mul_nonneg (sub_nonneg.mpr hn) h₂.le,mul_pos hp h₃]

theorem epsilon (hmax : max a h < 0.27) : eps C < 13/20 * max a h := by
  let m := min C.c C.s / max C.c C.s
  obtain ⟨hm,_,he,he',heq,_⟩ := ratios (m := m) (e := eps C) C.hc C.hs C.hcs rfl rfl
  have hsum : max C.c C.s + min C.c C.s = C.c+C.s := by
    rcases le_total C.c C.s with H|H
    · rw [max_eq_right H,min_eq_left H,add_comm]
    · rw [max_eq_left H,min_eq_right H]
  have hp : 0 < max C.c C.s := by
    nlinarith only [C.hcs,C.hc,C.hs,le_max_left C.c C.s,le_max_right C.c C.s]
  have hb : (max C.c C.s+min C.c C.s)*(1-max a h) < 1 := by
    rw [hsum]
    linarith only [(Projection.widths p.width p.top p.left).1,
      mul_le_mul_of_nonneg_left (le_max_right a h) C.hs,
      mul_le_mul_of_nonneg_left (show 1-max a h ≤ l by linarith only [p.hl,le_max_left a h]) C.hc]
  apply small_angle (p.ha.trans_le (le_max_left a h)) hmax hm he he' heq
  unfold m eps
  field_simp
  linarith only [hb]

private theorem small_a (hs : S₁+S₂ ≤ g a) : a < 4/15 ∧ 10/9*a < d := by
  have ha := p.ha
  have hg : 2-g a ≤ B₀ := by linarith only [p.base,hs]
  have hg' : 1+3*a ≤ B₀*(1+a) := by
    have h₁ : 2-B₀ ≤ g a := by linarith only [hg]
    unfold g at h₁
    rw [le_div_iff₀ (by positivity : 0 < 1+a)] at h₁
    linarith only [h₁]
  have hρ : Real.sqrt 2 < 1.415 := by
    nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have ha' : a < 4/15 := by
    linarith only [hg',mul_lt_mul_of_pos_right (p.diameter.trans hρ) (show 0 < 1+a by positivity)]
  refine ⟨ha', ?_⟩
  rcases le_total 1 d with hd|hd
  · linarith only [ha',hd]
  have h₂ : 2*a < d*(1+3*a) := by
    linarith only [mul_le_mul_of_nonneg_right hg' (sub_nonneg.mpr hd),
      mul_lt_mul_of_pos_right p.triangle (show 0 < 1+a by positivity)]
  have h₃ : 0 < d := pos_of_mul_pos_left (by linarith only [ha,h₂] : 0 < d*(1+3*a)) (by positivity)
  linarith only [h₂,mul_lt_mul_of_pos_left ha' h₃]

private theorem small_h (ha' : a < 4/15) :
    h < 0.27 ∧ 3/2*h < lam h*(1-h-Δ) := by
  have hz : z < 1/12 := by
    have hn := ((lt_min_iff.mp p.first).2).trans_le (delta_mono p.ha ha'.le (by norm_num))
    unfold N delta at hn
    rw [div_lt_div_iff₀ (by linarith only [p.hz] : 0 < 1+z) (by norm_num)] at hn
    linarith only [hn]
  have hd : Δ < 2/143 := by
    have ht := p.hd'.trans_le (delta_mono p.hz hz.le (by norm_num))
    norm_num [delta] at ht
    linarith only [ht]
  have hρ : rho < 0.415 := by
    unfold rho
    nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hh' : h < 0.27 := by
    by_contra! hh'
    have h₁ := increasing (by norm_num) hh' p.hh' (show Δ ≤ 3/20 by linarith only [hd])
    have h₂ := h₁.trans_lt ((lt_min_iff.mp p.second).1.trans hρ)
    norm_num [lam] at h₂
    linarith only [hd,h₂]
  have hh := p.hh
  refine ⟨hh',?_⟩
  unfold lam
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, lt_div_iff₀ (by nlinarith : 0 < 1-h^2)]
  have hp : 0 < 2*(1-h-Δ)-3/2*(1-h^2) := by
    linarith only [hd,hh',sq_nonneg (h-0.27)]
  linarith only [mul_pos hh hp]

/-- Equation (c:sigma). -/
theorem sigma : g a < S₁+S₂ := by
  by_contra! hs
  obtain ⟨ha,hd⟩ := p.small_a hs
  obtain ⟨hh',hM⟩ := p.small_h ha
  let M := max a h
  have hp : 0 < M := p.ha.trans_le (le_max_left a h)
  have hq : M < 0.27 := max_lt (by linarith only [ha]) hh'
  have he : eps C < 13/20*M := p.epsilon hq
  obtain ⟨hr,hu⟩ := p.chords
  have hr' : 1-β < 33/20*M := by
    have haM : a ≤ M := le_max_left a h
    linarith only [p.hl,haM,hr,he]
  have hb : 11/20 < β := by linarith only [hq,hr']
  have hh : 23/50*M < h := by
    rcases le_total a h with H|H
    · unfold M
      rw [max_eq_right H]
      linarith only [p.hh]
    · unfold M at he ⊢
      rw [max_eq_left H] at he ⊢
      linarith only [hu,he,hd,p.ha]
  have h₂ := (lt_min_iff.mp (lt_min_iff.mp p.second).2).2
  have hb₀ := p.hb
  rw [lt_div_iff₀ (by positivity : 0 < 2*β)] at h₂
  have hsqr := (sq_lt_sq₀ (sub_nonneg.mpr p.hb'.le) (by positivity)).mpr hr'
  linarith only [hp,hsqr,h₂,mul_lt_mul_of_pos_right hM hb₀,mul_lt_mul_of_pos_left hh hb₀,
    mul_lt_mul_of_pos_right hb hp,mul_lt_mul_of_pos_right hq hp]

omit p in
private theorem delta_eq (t : ℝ) : delta t = t * lam t := by
  unfold delta lam
  ring

/-- The unshifted and shifted supporting lines meet inside C. -/
theorem initial :
    ∃ u v : ℝ, 0 < u ∧ u < 1 ∧ 0 < v ∧ v < rho ∧
      v = lam β*(u-1+β) ∧ v = lam h*(u-h)-lam h*Δ ∧ C.Contains u v := by
  have hh := p.hh
  have hh' := p.hh'
  have hb := p.hb
  have hb' := p.hb'
  obtain ⟨hhb,hbg⟩ := p.angle
  have hl := Change.lam_pos hh (by linarith)
  have hl' := Change.lam_pos hb hb'
  have pos : 0 < lam β-lam h := by
    apply sub_pos.mpr
    unfold lam
    rw [div_lt_div_iff₀ (by nlinarith : 0 < 1-h^2) (by nlinarith : 0 < 1-β^2)]
    linarith only [mul_pos (sub_pos.mpr hhb) (show 0 < 1+h*β by positivity)]
  have hd : Δ < 3/7*h := by
    have hz := p.hz
    have hz' := p.small_z
    apply p.hd'.trans
    apply lt_trans _ (show 3/7*z < 3/7*h by linarith only [p.hzh])
    unfold delta
    rw [div_lt_iff₀ (by nlinarith : 0 < 1-z^2)]
    linarith only [mul_pos hz (show 0 < 3/7*(1-z^2)-2*z by nlinarith)]
  have margin : 0 < 1-β-h-Δ := by
    unfold g at hbg
    rw [lt_div_iff₀ (by positivity : 0 < 1+h)] at hbg
    apply pos_of_mul_pos_left _ (by positivity : 0 ≤ 1+h)
    linarith only [hbg,mul_lt_mul_of_pos_right hd (show 0 < 1+h by positivity),
      mul_lt_mul_of_pos_left hh' hh]
  let u := 1-β + lam h*(1-β-h-Δ)/(lam β-lam h)
  let v := lam β*(u-1+β)
  have hu : 1-β < u := lt_add_of_pos_right _ (div_pos (mul_pos hl margin) pos)
  have hu₀ := (sub_pos.mpr hb').trans hu
  obtain ⟨hM₀,hM₁⟩ := lt_min_iff.mp p.second
  have hM₂ := (lt_min_iff.mp hM₁).1
  rw [delta_eq] at hM₂
  have hu' : u < 1 := by
    have hi : lam h*(1-β-h-Δ)/(lam β-lam h) < β :=
      (div_lt_iff₀ pos).mpr (by linarith only [hM₂])
    unfold u
    linarith only [hi]
  have hv₀ : 0 < v := mul_pos hl' (by linarith only [hu])
  have hv : v = lam h*(u-h)-lam h*Δ := by
    have hi : (u-(1-β))*(lam β-lam h) = lam h*(1-β-h-Δ) := by
      unfold u
      rw [add_sub_cancel_left, div_mul_cancel₀ _ pos.ne']
    unfold v
    linarith only [hi]
  have hv' : v < rho := by
    linarith only [hv,hM₀,mul_lt_mul_of_pos_left hu' hl]
  have hl₁ : lam h < 1 := by
    unfold lam
    rw [div_lt_iff₀ (by nlinarith : 0 < 1-h^2)]
    nlinarith
  have hvu : v < u := by
    linarith only [hv,mul_lt_mul_of_pos_right hl₁ hu₀,mul_pos hl hh,mul_nonneg hl.le p.hd]
  refine ⟨u,v,hu₀,hu',hv₀,hv',rfl,hv,?_⟩
  rcases p.cover u v hv₀ hvu hu' with H|H|H
  · exact (lt_irrefl v H).elim
  · linarith only [H,hv]
  · exact H

omit p in
/-- At x = ρ the two caps coincide. -/
private theorem cap_rho (hx : 0 < x) (hx' : x < 1) (h₁ : N h < delta x)
    (h₂ : N h < (1-x)^2/(2*x)) : N h < rho := by
  have id : rho^2+2*rho = 1 := by
    unfold rho
    linarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  rcases le_total x rho with H|H
  · have ht : x^2+2*x ≤ 1 := by nlinarith only [id,hx,H]
    apply h₁.trans_le
    apply le_trans _ H
    unfold delta
    rw [div_le_iff₀ (by nlinarith : 0 < 1-x^2)]
    linarith only [mul_le_mul_of_nonneg_left ht hx.le]
  · apply h₂.trans_le
    rw [div_le_iff₀ (by positivity : 0 < 2*x)]
    have hr : 0 < rho := by
      unfold rho
      nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg 2]
    linarith only [id,mul_nonneg (sub_nonneg.mpr H) (show 0 ≤ 2+rho-x by linarith)]

theorem new_bounds (hbx : β ≤ x) (hx : x < 1) (hcap : N h < delta x)
    (hs : x-β ≤ (lam h*Δ/(1-h+h*lam h+lam h*Δ))*(1-β+(1-h)/lam β)) :
    N h < min rho (min (delta x) ((1-x)^2/(2*x))) ∧
    S₁+S₂ < 1+q l-D x h := by
  have hbg := p.angle.2
  have hm := (lt_min_iff.mp (lt_min_iff.mp p.second).2).1
  have hn := (lt_min_iff.mp p.first).2
  have hd := p.hd'
  rw [delta_eq] at hm hn hd
  have hmove := Change.move_bound p.hb hbx p.hh p.hh' p.hd p.small_delta hbg hm rfl hs
  have hreserve := Change.reserve p.ha p.ha' p.hz p.small_z hn hd
  have hgain := Change.gain p.hb p.hh p.hh' p.hd hbg hreserve.le p.leg₁ p.leg₂
  obtain ⟨hdlt,hlegs⟩ := Change.transfer_left p.hb hbx hx p.hd hmove hgain p.sigma p.ha p.hl p.hl'
  have hx₀ := p.hb.trans_le hbx
  have hp := sub_pos.mpr hdlt
  rw [Change.factor hx₀ hx] at hp
  have hcap' := sub_pos.mp (pos_of_mul_pos_right hp (Change.lam_pos hx₀ hx).le)
  exact ⟨lt_min (cap_rho hx₀ hx hcap hcap') (lt_min hcap hcap'), by linarith only [hlegs]⟩

theorem new_right (hbx : β ≤ x) (hx : x < 1) : C.Contains (1-x) 0 := by
  have hr := p.right
  have ho := p.origin
  unfold Square.Contains Inside at hr ho ⊢
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [ho.1,mul_nonneg C.hc (sub_nonneg.mpr hx.le)]
  · linarith only [hr.2.1,mul_le_mul_of_nonneg_left hbx C.hc]
  · linarith only [hr.2.2.1,mul_le_mul_of_nonneg_left hbx C.hs]
  · linarith only [ho.2.2.2,mul_nonneg C.hs (sub_nonneg.mpr hx.le)]

theorem new_triangle : B₀*(1-h-eps C) < 1 := by
  rcases le_total 0 B₀ with H|H
  · have h₁ : 1-h-eps C ≤ 1-d := by linarith only [p.chords.2]
    exact (mul_le_mul_of_nonneg_left h₁ H).trans_lt p.triangle
  · obtain ⟨_,_,_,he,_,_⟩ := ratios (m := min C.c C.s / max C.c C.s) (e := eps C)
      C.hc C.hs C.hcs rfl rfl
    have hp : 0 ≤ 1-h-eps C := by linarith only [he,p.hh']
    exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg H hp) (by norm_num)

/-- The exact five-point data obtained from the shifted supporting lines. -/
theorem toBottomExact : ∃ x u v : ℝ, BottomExact C x h l u v B₀ (S₁+S₂) := by
  obtain ⟨X₀,Y₀,hx₀,hx₁,hy₀,hy₁,hline,hshift,h₀⟩ := p.initial
  obtain ⟨_,_,_,_,_,hc,hv,x,hbx,hx,hu,_,_,hcap,_,hs⟩ :=
    Intersection.reparameterize p.hh p.hh' p.angle.1 p.hb' p.hd hx₀ hx₁ hy₀ hy₁
      hline hshift h₀ p.top
  obtain ⟨cap,legs⟩ := p.new_bounds hbx hx hcap hs
  have hx₀' := p.hb.trans_le hbx
  have line : ∀ u v : ℝ, u = 1-x+H x*v → v = lam x*(u-1+x) := by
    intro u v h
    have den : 0 < 1-x^2 := by nlinarith only [hx₀',hx]
    rw [h]
    unfold lam H
    field_simp
    ring
  exact ⟨x,_,_,p.width,hx₀',hx,p.hh,by linarith only [p.hh'],cap,
    by linarith only [p.hl,p.ha'],p.hl',p.origin,p.left,p.new_right hbx hx,
    p.top,hc,line _ _ hu,hv,p.base,legs,p.new_triangle,p.diameter⟩

end SecondCase

/-- Exclusion of the second case from the scalar corner estimates, the
axial membership tests, the covering test in the open wedge and bottom data. -/
theorem second_case (C : Square) (a z h β Δ l d S₁ S₂ B₀ : ℝ) :
    ¬ SecondCase C a z h β Δ l d S₁ S₂ B₀ := by
  intro p
  obtain ⟨x,u,v,H⟩ := p.toBottomExact
  exact bottom_exact C x h l u v B₀ (S₁+S₂) H

end SixCover
