import SixCover.Arms
import SixCover.Reflected
import SixCover.Join
import SixCover.Angle
import SixCover.Right

/-!
Two alternatives expressed with six actual squares. ThreeJoined builds
these data from the three joins. Orient transports the original labels.
-/
noncomputable section
namespace SixCover

theorem Wedge.center {C : Square} {a h Δ : ℝ} (w : Wedge C a h Δ) :
    C.Contains 0 0 := by
  rcases w.cover 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    with h|h|h|h|h|h
  · linarith only [distance w.small₁ h w.leftBottom]
  · linarith only [distance w.small₂ h w.rightBottom]
  · linarith only [distance w.small₃ h w.rightTop]
  · linarith only [distance w.small₄ h w.leftTop]
  · exact (lt_irrefl _ (w.below _ _ h)).elim
  · exact h

/-- Length and height information about three actual points of the bottom square.
The two ends are not required to be the extrema of a chord. -/
structure BaseData (F : Square) (B d J : ℝ) where
  left : ℝ
  right : ℝ
  height : ℝ
  L : F.Contains left (-1)
  R : F.Contains right (-1)
  T : F.Contains 0 (height-1)
  len : right-left = B
  nonneg : 0 ≤ B
  lower : 1-d-J ≤ height

theorem BaseData.bounds {F : Square} {B d J : ℝ} (p : BaseData F B d J) (hw : F.w < 1) :
    B < Real.sqrt 2 ∧ B*(1-d-J) < 1 := by
  have h := distance hw p.R p.L
  rw [p.len] at h
  have hb : B < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by linarith)
  have ht := Chords.triangle hw p.L p.R p.T
  rw [p.len] at ht
  have ht' : B*p.height < 1 := by
    simp only [sub_self, mul_zero, sub_zero, sub_neg_eq_add,sub_add_cancel] at ht
    linarith only [le_abs_self (B*p.height),ht]
  exact ⟨hb,by linarith only [ht',mul_le_mul_of_nonneg_left p.lower p.nonneg]⟩

/-- The first alternative uses the reflected family. -/
structure UpperData (C : Square) (a z l r u d Δ S₁ S₂ B J : ℝ) where
  w : Wedge C a z 0
  ha : 0 < a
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
  left : C.Contains (-r) 0
  right : C.Contains l 0
  top : C.Contains 0 u
  down : C.Contains 0 (-d)
  short : S₁ < 1-D a z
  endpoints : Δ < 1-r → Right.Endpoints Δ r S₂
  base : 2-(S₁+S₂) ≤ B
  error : J ≤ E z
  bottom : BaseData w.F B d J

/-- The second alternative uses the unreflected family. -/
structure LowerData (C : Square) (a z h β Δ d S₁ S₂ B : ℝ) where
  w : Wedge C β h Δ
  ha : 0 < a
  ha' : a < 1
  hz : 0 < z
  hb : 0 < β
  e₂ : ℝ
  R : ℝ
  reach : 1-e₂ ≤ R
  right₃ : w.Q₃.Contains 1 (1-R)
  axis₃ : w.Q₃.Contains 0 (1-z)
  hd : 0 ≤ Δ
  hd' : Δ < delta z
  first : N z < min rho (delta a)
  excess : e₂ < min rho (min (delta β) ((1-β)^2/(2*β)))
  leg₁ : S₁ < g a - lam a*N z
  leg₂ : S₂ < g β - lam β*e₂
  angle₁ : a = w.Q₁.c/(1+w.Q₁.s)
  angle₄ : z = w.Q₄.c/(1+w.Q₄.s)
  mid₄ : w.Q₄.Contains 0 1
  down : C.Contains 0 (-d)
  base : 2-(S₁+S₂) ≤ B
  bottom : BaseData w.F B d 0

theorem no_upper {C : Square} {a z l r u d Δ S₁ S₂ B J : ℝ}
    (p : UpperData C a z l r u d Δ S₁ S₂ B J) : False := by
  obtain ⟨diam,tri⟩ := p.bottom.bounds p.w.smallF
  exact upper_case C a z l r u d Δ S₁ S₂ B J
    ⟨p.w.smallC,p.ha,p.w.lowerLt,p.hz,p.hz',p.cap,p.hΔ,p.hΔ',p.hl,p.hl',p.hr,
     p.hr',p.hu,p.w.center,p.left,p.right,p.top,p.down,wedge_cover_zero p.w,
     p.short,(fun h => Right.bound p.hΔ p.hr p.hr' h (p.endpoints h)),p.base,p.error,tri,diam⟩

theorem no_lower {C : Square} {a z h β Δ d S₁ S₂ B : ℝ}
    (p : LowerData C a z h β Δ d S₁ S₂ B) : False := by
  obtain ⟨diam,tri⟩ := p.bottom.bounds p.w.smallF
  rw [sub_zero] at tri
  have hρ := (lt_min_iff.mp p.first).1
  obtain ⟨hz',hd'⟩ := Angle.left_join p.hz hρ p.hd'
  obtain ⟨hzh,hh',hm,_,_,_⟩ := Angle.global_angle p.w p.hz hρ p.hd'
    (lt_min_iff.mp p.excess).1 p.reach p.right₃ p.axis₃
  have hh := p.hz.trans hzh
  have hb := p.hb
  have hN : N h = lam h*(1-h) := by
    have den : 0 < 1-h^2 := by nlinarith only [hh,hh']
    unfold N lam
    rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity : 1+h ≠ 0) den.ne']
    ring
  rw [hN, ← mul_sub] at hm
  have hg : β < g h := by
    have h₁ : delta h < lam h*(1-h-Δ) := by
      have den : 0 < 1-h^2 := by nlinarith only [hh,hh']
      unfold delta lam
      rw [div_mul_eq_mul_div,div_lt_div_iff₀ den den]
      exact (mul_lt_mul_iff_left₀ den).mpr
        (by linarith only [mul_pos hh (show 0 < 1-2*h-Δ by linarith)])
    have h₂ := h₁.trans (hm.trans (lt_min_iff.mp (lt_min_iff.mp p.excess).2).2)
    unfold delta at h₂
    rw [div_lt_div_iff₀ (by nlinarith only [hh,hh'] : 0 < 1-h^2)
      (by positivity : 0 < 2*β)] at h₂
    have hs : (h*(1+β))^2 < (1-β)^2 := by linarith only [h₂]
    have ht := (sq_lt_sq₀ (by positivity : 0 ≤ h*(1+β))
      (sub_nonneg.mpr p.w.lowerLt.le)).mp hs
    unfold g
    rw [lt_div_iff₀ (by positivity : 0 < 1+h)]
    linarith only [ht]
  have hleg : S₂ < g β - lam β*(lam h*(1-h-Δ)) := by
    have v := Change.lam_pos hb p.w.lowerLt
    linarith only [p.leg₂,mul_lt_mul_of_pos_left hm v]
  obtain ⟨l,hl,hl',left,right,top⟩ := Arms.three_points p.w p.ha p.ha' p.hz hz'
    hzh hh' p.hb p.w.lowerLt hg p.hd' p.angle₁ p.mid₄ p.angle₄
  exact second_case C a z h β Δ l d S₁ S₂ B
    ⟨p.w.smallC,p.ha,p.ha',p.hz,hzh,hh',p.hb,p.w.lowerLt,p.hd,p.hd',p.first,
     hm.trans p.excess,p.leg₁,hleg,hl,hl',p.w.center,left,right,top,p.down,p.base,diam,
     tri,wedge_cover p.w⟩

end SixCover
