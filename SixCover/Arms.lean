import SixCover.Wedge
import SixCover.Chords

/-!
The axial points of the central square in section 8.2.
All corner squares are kept in the original coordinates.
-/
noncomputable section
namespace SixCover.Arms

variable {C : Square} {a z h β Δ r u₂ l : ℝ}

private lemma angle_eq {s c t : ℝ} (hc : 0 ≤ c) (hcs : c^2+s^2 = 1)
    (ht : t = s/(1+c)) : s*t = 1-c := by
  have hp : 0 < 1+c := by positivity
  apply mul_right_cancel₀ hp.ne'
  have hs := (eq_div_iff hp.ne').mp ht
  linarith only [hcs,congrArg (fun u : ℝ => s*u) hs]

/-- The margin comes from β < g(h) and the earlier bound z < 21/80. -/
lemma margin (hz : 0 < z) (hz' : z < 21/80) (hzh : z < h) (hh : h < 2/5)
    (hβ : β < g h) (hd : Δ < delta z) : h+Δ < 1-β := by
  have hh₀ := hz.trans hzh
  have hd' : delta z < z*g z := by
    unfold delta g
    rw [← mul_div_assoc,div_lt_div_iff₀ (by nlinarith : 0 < 1-z^2)
      (by positivity : 0 < 1+z)]
    linarith only [mul_pos (show 0 < (1-z)^2-2*z by
      linarith only [sq_nonneg (z-21/80),hz']) (show 0 < z*(1+z) by positivity)]
  have hi : z*g z < h*g h := by
    unfold g
    rw [← mul_div_assoc,← mul_div_assoc,
      div_lt_div_iff₀ (by positivity : 0 < 1+z) (by positivity : 0 < 1+h)]
    linarith only [mul_pos (sub_pos.mpr hzh) (show 0 < 1-h-z-h*z by nlinarith)]
  have he : h+h*g h = 1-g h := by
    unfold g
    field_simp
    ring
  linarith only [hd,hd',hi,he,hβ]

variable (w : Wedge C β h Δ)
include w

private lemma on_right {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) (hmargin : h+Δ < x)
    (h₂ : ¬ w.Q₂.Contains x 0) : C.Contains x 0 := by
  rcases w.cover x 0 (by linarith) hx' (by norm_num) (by norm_num) with H|H|H|H|H|H
  · nlinarith only [distance w.small₁ H w.leftBottom,hx,sq_nonneg x]
  · exact (h₂ H).elim
  · have ht := angle_eq w.Q₃.hc w.Q₃.hcs w.upperAngle
    linarith only [(Projection.widths w.small₃ w.edge H).2,ht,
      mul_le_mul_of_nonneg_left w.length w.Q₃.hs,
      mul_le_mul_of_nonneg_left hmargin.le w.Q₃.hs]
  · nlinarith only [distance w.small₄ H w.leftTop,hx,sq_nonneg x]
  · exact (lt_irrefl _ (w.below _ _ H)).elim
  · exact H

/-- A direct projection at x = 1-β avoids the use of an endpoint limit. -/
theorem right (hb : 0 < β) (hb' : β < 1) (hmargin : h+Δ < 1-β) :
    C.Contains (1-β) 0 := by
  apply on_right w (by linarith) (by linarith) hmargin
  intro H
  have ht := angle_eq w.Q₂.hc w.Q₂.hcs w.lowerAngle
  linarith only [ht,(Projection.widths w.small₂ H w.rightBottom).2]

/-- The stronger reach inequality follows if the two axial endpoints are known. -/
theorem reach (hb : 0 < β) (hb' : β < 1) (hmargin : h+Δ < 1-β)
    (hu : 0 ≤ u₂) (hu' : u₂ < β)
    (endC : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → C.Contains x 0 → x ≤ r)
    (endQ : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → w.Q₂.Contains x 0 → 1-u₂ ≤ x) :
    1-u₂ ≤ r ∧ C.Contains (1-β) 0 := by
  have H := right w hb hb' hmargin
  have hr := endC _ (by linarith) (by linarith) H
  refine ⟨?_,H⟩
  by_contra! hr'
  let x := (r+1-u₂)/2
  have hx : 0 < x := by unfold x; linarith
  have hx' : x ≤ 1 := by unfold x; linarith
  have hx₂ : x < 1-u₂ := by unfold x; linarith
  have H' := on_right w hx hx' (by unfold x; linarith)
    (fun h => hx₂.not_ge (endQ x hx.le hx' h))
  have := endC x hx.le hx' H'
  unfold x at this
  linarith

theorem top (hzh : z < h) (hh : h < 2/5) (hz : 0 < z)
    (h₄ : z = w.Q₄.c/(1+w.Q₄.s)) : C.Contains 0 (1-h) := by
  have hh₀ := hz.trans hzh
  rcases w.cover 0 (1-h) (by norm_num) (by norm_num) (by linarith) (by linarith)
    with H|H|H|H|H|H
  · nlinarith only [distance w.small₁ H w.leftBottom,hh,sq_nonneg h]
  · nlinarith only [distance w.small₂ H w.rightBottom,hh,sq_nonneg h]
  · have ht := angle_eq w.Q₃.hc w.Q₃.hcs w.upperAngle
    linarith only [ht,(Projection.widths w.small₃ w.rightTop H).1]
  · have ht := angle_eq w.Q₄.hs (by rw [add_comm]; exact w.Q₄.hcs) h₄
    linarith only [ht,(Projection.widths w.small₄ w.leftTop H).2,
      mul_le_mul_of_nonneg_left hzh.le w.Q₄.hc]
  · linarith only [w.below _ _ H,hh]
  · exact H

theorem left (ha : 0 < a) (ha' : a < 1)
    (hang : a = w.Q₁.c/(1+w.Q₁.s)) (hm : w.Q₄.Contains 0 1) :
    C.Contains (-(1-a)) 0 := by
  rcases w.cover (-(1-a)) 0 (by linarith) (by linarith) (by norm_num) (by norm_num)
    with H|H|H|H|H|H
  · have ht := angle_eq w.Q₁.hs (by rw [add_comm]; exact w.Q₁.hcs) hang
    linarith only [ht,(Projection.widths w.small₁ H w.leftBottom).1]
  · linarith only [distance w.small₂ H w.rightBottom,ha',sq_nonneg (1-a)]
  · linarith only [distance w.small₃ H w.rightTop,ha',sq_nonneg (1-a)]
  · have ht := Chords.triangle w.small₄ w.leftTop hm H
    norm_num at ht
  · exact (lt_irrefl _ (w.below _ _ H)).elim
  · exact H

/-- The width deficit in the lower left square gives a strictly longer
left extension. The explicit choice works even when the square is very close
to unit width. -/
theorem left_strict (ha : 0 < a) (ha' : a < 1)
    (hang : a = w.Q₁.c/(1+w.Q₁.s)) (hm : w.Q₄.Contains 0 1) :
    ∃ l : ℝ, 1-a < l ∧ l ≤ 1 ∧ C.Contains (-l) 0 := by
  let t := min a (1-w.Q₁.w)/2
  have ht : 0 < t := half_pos (lt_min ha (sub_pos.mpr w.small₁))
  have ht₁ : t ≤ a := by
    unfold t
    linarith only [ha,min_le_left a (1-w.Q₁.w)]
  have ht₂ : t < 1-w.Q₁.w := by
    unfold t
    linarith only [w.small₁,min_le_right a (1-w.Q₁.w)]
  let l := 1-a+t
  have hl : 0 < l := by unfold l; linarith
  have hl' : l ≤ 1 := by unfold l; linarith
  refine ⟨l,by unfold l; linarith,hl',?_⟩
  rcases w.cover (-l) 0 (by linarith) (by linarith) (by norm_num) (by norm_num)
    with H|H|H|H|H|H
  · have he := angle_eq w.Q₁.hs (by rw [add_comm]; exact w.Q₁.hcs) hang
    have hc : w.Q₁.c ≤ 1 := by nlinarith only [w.Q₁.hcs,sq_nonneg w.Q₁.s]
    unfold l at H
    linarith only [he,H.2.1,w.leftBottom.1,ht₂,mul_le_mul_of_nonneg_right hc ht.le]
  · linarith only [distance w.small₂ H w.rightBottom,hl,sq_nonneg l]
  · linarith only [distance w.small₃ H w.rightTop,hl,sq_nonneg l]
  · have he := Chords.triangle w.small₄ w.leftTop hm H
    norm_num at he
  · exact (lt_irrefl _ (w.below _ _ H)).elim
  · exact H

theorem three_points (ha : 0 < a) (ha' : a < 1) (hz : 0 < z) (hz' : z < 21/80)
    (hzh : z < h) (hh : h < 2/5) (hb : 0 < β) (hb' : β < 1)
    (hβ : β < g h) (hd : Δ < delta z)
    (hang : a = w.Q₁.c/(1+w.Q₁.s)) (hm : w.Q₄.Contains 0 1)
    (h₄ : z = w.Q₄.c/(1+w.Q₄.s)) :
    ∃ l : ℝ, 1-a < l ∧ l ≤ 1 ∧ C.Contains (-l) 0 ∧
      C.Contains (1-β) 0 ∧ C.Contains 0 (1-h) := by
  obtain ⟨l,hl,hl',hL⟩ := left_strict w ha ha' hang hm
  exact ⟨l,hl,hl',hL,right w hb hb' (margin hz hz' hzh hh hβ hd),top w hzh hh hz h₄⟩

end SixCover.Arms
