import SixCover.Domain
import SixCover.Scaling
import SixCover.SmallX
import SixCover.SmallM
import SixCover.Small
import SixCover.High
import SixCover.Middle
import SixCover.Positive
import SixCover.Negative

/-!
The geometric five-point lemma. The input uses the two original supporting
lines and five membership tests. No derived scalar inequality is assumed.
-/
noncomputable section
namespace SixCover

theorem eliminate {x y m l e : ℝ} (p : Params x y m l e)
    (s : Plus x y m l e ∨ Minus x y m l e) : False := by
  have hx : 0.3 < x := by
    by_contra! h
    exact small_x p (by linarith only [h])
  have hy : 1/32 < y := by
    by_contra! h
    rcases lt_or_ge m (2/5) with hm | hm
    · exact exclude_small_m p hx h hm
    · exact exclude_small_big p s hx h hm
  have hx' := x_bound p hy
  have hy' : y < 0.19 := by
    by_contra! h
    exact high p h
  have hm : 0.56 < m := by
    by_contra! h
    exact exclude_middle p s hx hx' hy hy' h
  rcases s with s | s
  · exact exclude_positive p s hx hx' hy hy' hm
  · exact exclude_negative p s hx hx' hy hy' hm

theorem ratios {c s m e : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s)
    (hcs : c^2+s^2=1) (hm : m = min c s / max c s) (he : e = 1 / max c s - 1) :
    0 ≤ m ∧ m ≤ 1 ∧ 0 ≤ e ∧ e < 0.415 ∧ (1+e)^2 = 1+m^2 ∧ e ≤ m^2/2 := by
  have h : (max c s)^2+(min c s)^2 = 1 := by
    rcases le_total c s with h|h
    · rw [max_eq_right h,min_eq_left h,add_comm,hcs]
    · rw [max_eq_left h,min_eq_right h,hcs]
  have a := le_max_left c s
  have b := le_max_right c s
  have d : 0 < max c s := by nlinarith
  have g : max c s ≤ 1 := by nlinarith only [h,sq_nonneg (min c s)]
  have m0 : 0 ≤ m := hm ▸ div_nonneg (le_min hc hs) d.le
  have m1 : m ≤ 1 := by rw [hm,div_le_iff₀ d]; simp
  have e0 : 0 ≤ e := by rw [he,sub_nonneg,le_div_iff₀ d]; linarith
  have ee : (1+e)^2 = 1+m^2 := by
    rw [he,hm]
    field_simp
    linarith only [h]
  exact ⟨m0,m1,e0,by nlinarith only [ee,m0,m1,e0],ee,by nlinarith only [ee,sq_nonneg e]⟩

def eps (C : Square) : ℝ := 1 / max C.c C.s - 1

/-- The original inequalities, incidence conditions and two line equations
of section 7, including the proposed bottom chord b. -/
structure Configuration (C : Square) (x y l u v b : ℝ) : Prop where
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
  lower : D x y-q l-K y < b-1
  upper : b-1 < min rho ((eps C+y+E y)/(1-eps C-y-E y))

/-- The five-point lemma in geometric coordinates. -/
theorem five_point (C : Square) (x y l u v b : ℝ) : ¬ Configuration C x y l u v b := by
  intro f
  obtain ⟨y1,xy,sm,cap1,cap2,lo,hi,ey,r⟩ := domain f.hx f.hx' f.hy f.hy' f.cap
  have cr := cross_eq f.hx f.hx' f.hy xy f.line₁ f.line₂
  have meet : C.Contains (X x y) (Y x y) := by
    have t := f.meet
    rw [cr.1, cr.2] at t
    exact t
  let m := min C.c C.s / max C.c C.s
  obtain ⟨m0,m1,e0,e1,ee,el⟩ :=
    ratios (m:=m) (e:=eps C) C.hc C.hs C.hcs rfl rfl
  obtain ⟨ch,area,diag,left,diam,s⟩ :=
    projection (m:=m) (e:=eps C) C.hc C.hs C.hcs f.width f.hx' f.hy' xy
      f.hl lo rfl rfl f.left f.right f.top meet
  obtain ⟨gap,tri⟩ := lt_min_iff.mp (lt_trans f.lower f.upper)
  exact eliminate ⟨f.hx,f.hx',f.hy,y1,xy,sm,cap1,cap2,m0,m1,e0,e1,ee,el,
    f.hl,f.hl',ch,area,diag,left,lo,hi,diam,gap.trans r,tri,
    by linarith only [ey,y1,e1]⟩ s

end SixCover
