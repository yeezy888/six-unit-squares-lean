import SixCover.Frame
import SixCover.Symm
import SixCover.Vertical
import SixCover.Axial

/-! Axial endpoints, corner estimates and elementary exclusions for the
three-midpoint case. -/
noncomputable section
namespace SixCover.Three

variable {Q A B D E C F : Square} {x y a b e d z t r : ℝ}

lemma closedPath (Q : Square) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    IsClosed {u | Q.Contains (f u) (g u)} := by
  have hp : Continuous (fun u => Q.c * f u + Q.s * g u) :=
    (continuous_const.mul hf).add (continuous_const.mul hg)
  have hq : Continuous (fun u => -Q.s * f u + Q.c * g u) :=
    (continuous_const.mul hf).add (continuous_const.mul hg)
  simp only [Square.Contains, Inside, Set.setOf_and]
  exact (isClosed_le continuous_const hp).inter ((isClosed_le hp continuous_const).inter
    ((isClosed_le continuous_const hq).inter (isClosed_le hq continuous_const)))

lemma closedH (Q : Square) (y : ℝ) : IsClosed {x | Q.Contains x y} :=
  closedPath Q continuous_id continuous_const

lemma closedV (Q : Square) (x : ℝ) : IsClosed {y | Q.Contains x y} :=
  closedPath Q continuous_const continuous_id

lemma max_on {P : ℝ → Prop} (hc : IsClosed {x | P x}) (hp : P a) (hab : a ≤ b) :
    ∃ u, a ≤ u ∧ u ≤ b ∧ P u ∧ ∀ x, x ≤ b → P x → x ≤ u := by
  obtain ⟨u,⟨⟨ha,hb⟩,hu⟩,hm⟩ := (isCompact_Icc.inter_right hc).exists_isMaxOn
    ⟨a,⟨le_rfl,hab⟩,hp⟩ continuous_id.continuousOn
  refine ⟨u,ha,hb,hu,?_⟩
  intro x hx H
  rcases le_total x a with h|h
  · exact h.trans ha
  · exact hm ⟨⟨h,hx⟩,H⟩

lemma limits {P : ℝ → Prop} (hc : IsClosed {x | P x}) (hab : a < b)
    (h : ∀ x, a < x → x < b → P x) : P a ∧ P b := by
  have hs : Set.Ioo a b ⊆ {x | P x} := fun x H => h x H.1 H.2
  have hl := closure_minimal hs hc
  rw [closure_Ioo hab.ne] at hl
  exact ⟨hl ⟨le_rfl,hab.le⟩,hl ⟨hab.le,le_rfl⟩⟩

lemma positive_axis {P : ℝ → Prop} (hc : IsClosed {x | P x}) (h : ¬ P 0) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ ¬ P x := by
  by_contra! hn
  exact h (limits hc (by norm_num : (0:ℝ)<1) hn).1

lemma midH {x₁ x₂ y x : ℝ} (h₁ : Q.Contains x₁ y) (h₂ : Q.Contains x₂ y)
    (hx₁ : x₁ ≤ x) (hx₂ : x ≤ x₂) : Q.Contains x y := by
  unfold Square.Contains Inside at *
  exact ⟨by linarith only [h₁.1,mul_le_mul_of_nonneg_left hx₁ Q.hc],
    by linarith only [h₂.2.1,mul_le_mul_of_nonneg_left hx₂ Q.hc],
    by linarith only [h₂.2.2.1,mul_le_mul_of_nonneg_left hx₂ Q.hs],
    by linarith only [h₁.2.2.2,mul_le_mul_of_nonneg_left hx₁ Q.hs]⟩

lemma midV {y₁ y₂ y x : ℝ} (h₁ : Q.Contains x y₁) (h₂ : Q.Contains x y₂)
    (hy₁ : y₁ ≤ y) (hy₂ : y ≤ y₂) : Q.Contains x y := by
  have h := midH ((Q.swap_mem y₁ x).mpr h₁) ((Q.swap_mem y₂ x).mpr h₂) hy₁ hy₂
  simpa using h

lemma rho_lt : rho < 0.415 := by
  unfold rho
  nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

lemma diameter {x y X Y : ℝ} (hw : Q.w < 1) (h : Q.Contains x y) (k : Q.Contains X Y) :
    y-Y < 1+rho := by
  have he : (y-Y)^2 < 2 := by linarith only [distance hw h k,sq_nonneg (x-X)]
  unfold rho
  linarith only [Real.lt_sqrt_of_sq_lt he]

lemma height {X : ℝ} (hw : Q.w < 1) (h : Q.Contains X (-1)) (k : Q.Contains x y) : y < rho := by
  linarith only [diameter hw k h]

lemma no_above {X : ℝ} (hw : Q.w < 1) (h : Q.Contains X (-1)) : ¬ Q.Contains x 1 := by
  intro k
  linarith only [height hw h k,rho_lt]

lemma no_below {X : ℝ} (hw : Q.w < 1) (h : Q.Contains X 1) : ¬ Q.Contains x (-1) := by
  intro k
  exact no_above hw k h

lemma no_right {Y : ℝ} (hw : Q.w < 1) (h : Q.Contains (-1) Y) : ¬ Q.Contains 1 y := by
  intro k
  linarith only [distance hw h k,sq_nonneg (Y-y)]

lemma no_left {Y : ℝ} (hw : Q.w < 1) (h : Q.Contains 1 Y) : ¬ Q.Contains (-1) y :=
  fun k => no_right hw k h

lemma off_left {Y : ℝ} (hw : Q.w < 1) (h : Q.Contains (-1) Y) (hy : Y^2 = 1)
    (hx : 0 ≤ x) : ¬ Q.Contains x 0 := by
  intro k
  linarith only [distance hw h k,hx,hy,sq_nonneg x]

lemma off_right {Y : ℝ} (hw : Q.w < 1) (h : Q.Contains 1 Y) (hy : Y^2 = 1)
    (hx : x ≤ 0) : ¬ Q.Contains x 0 := by
  intro k
  linarith only [distance hw h k,hx,hy,sq_nonneg x]

lemma off_top {X : ℝ} (hw : Q.w < 1) (h : Q.Contains X 1) (hx : X^2 = 1)
    (hy : y ≤ 0) : ¬ Q.Contains 0 y := by
  intro k
  linarith only [distance hw h k,hx,hy,sq_nonneg y]

lemma off_bottom {X : ℝ} (hw : Q.w < 1) (h : Q.Contains X (-1)) (hx : X^2 = 1)
    (hy : 0 ≤ y) : ¬ Q.Contains 0 y := by
  intro k
  linarith only [distance hw h k,hx,hy,sq_nonneg y]

lemma miss_axis {X : ℝ} (hw : Q.w < 1) (h : Q.Contains X (-1)) (hm : Q.Contains X 0)
    (hx : X^2 = 1) : ¬ Q.Contains 0 y := by
  intro k
  have ht := Chords.triangle hw h hm k
  simp only [sub_self,zero_sub,zero_mul,sub_neg_eq_add,zero_add,mul_one] at ht
  have hh : |X| < 1 := by linarith only [ht]
  nlinarith only [abs_lt.mp hh,hx]

lemma miss_axis_top {X : ℝ} (hw : Q.w < 1) (h : Q.Contains X 1) (hm : Q.Contains X 0)
    (hx : X^2 = 1) : ¬ Q.Contains 0 y := by
  intro k
  have ht := Chords.triangle hw h hm k
  simp only [sub_self,zero_sub,zero_mul,mul_neg,mul_one,abs_neg] at ht
  have hh : |X| < 1 := by linarith only [ht]
  nlinarith only [abs_lt.mp hh,hx]

lemma miss_middle {X : ℝ} (hw : Q.w < 1) (h : Q.Contains X 1) (hm : Q.Contains 0 1)
    (hx : X^2 = 1) : ¬ Q.Contains x 0 := by
  intro k
  have ht := Chords.triangle hw h hm k
  simp only [sub_self,zero_sub,mul_zero,sub_zero,mul_neg,mul_one,abs_neg] at ht
  have hh : |X| < 1 := by linarith only [ht]
  nlinarith only [abs_lt.mp hh,hx]

/-- Obtain coordinates relative to the bottom right vertex. -/
def localBR (Q : Square) : Square :=
  ⟨Q.c,Q.s,Q.b+Q.c+Q.s,Q.c-Q.s-Q.a-Q.w,Q.w,Q.hc,Q.hs,Q.hcs,Q.hw⟩

@[simp] lemma local_mem {v u : ℝ} :
    (localBR Q).Contains v u ↔ Q.Contains (1-u) (v-1) := by
  simp only [localBR,Square.Contains,Inside]
  constructor <;> rintro ⟨i,j,k,l⟩ <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith

/-- In a frame with the distinguished corner at the bottom right, the short
length equals 1−d, the long length 1+e, and t is the half-angle parameter. -/
structure Leg (Q : Square) (e d t : ℝ) : Prop where
  width : Q.w < 1
  corner : Q.Contains 1 (-1)
  mid : Q.Contains 1 0
  endpoint : Q.Contains 1 e
  short : Q.Contains d (-1)
  defn : t = Q.s/(1+Q.c)
  e0 : 0 ≤ e
  cap : e < min rho (min (delta t) ((1-t)^2/(2*t)))
  d1 : d ≤ 1
  t0 : 0 < t
  t1 : t < 1
  lower : N t+lam t*e < d
  upper : 1-d < g t-lam t*e
  et : e < t
  tq : t < q d
  cost : t+4/3*e < d
  axis : ∀ x, Q.Contains x 0 → 1-x < t

lemma get_leg (hw : Q.w < 1) (ho : Q.Contains 1 (-1)) (he : Q.Contains 1 e)
    (hd : Q.Contains d (-1)) (he₀ : 0 ≤ e) (hd₁ : d ≤ 1) :
    Leg Q e d (Q.s/(1+Q.c)) := by
  have hm := midV ho he (by norm_num : (-1:ℝ) ≤ 0) he₀
  have o : (localBR Q).Contains 0 0 := by simpa using ho
  have L : (localBR Q).Contains (1+e) 0 := by simpa using he
  have S : (localBR Q).Contains 0 (1-d) := by simpa using hd
  have U : (localBR Q).Contains 1 0 := by simpa using hm
  obtain ⟨_,_,v,hv,hv₀,hv₁,_,cap,_,_,hlo,hup,het,htq,cost,_,_⟩ :=
    corner_estimate (localBR Q).hc (localBR Q).hs (localBR Q).hcs (show (localBR Q).w < 1 from hw)
      he₀ hd₁ le_rfl o L S U
  change v = Q.s/(1+Q.c) at hv
  subst v
  refine ⟨hw,ho,hm,he,hd,rfl,he₀,cap,hd₁,hv₀,hv₁,hlo,hup,het,htq,by linarith only [cost,he₀],?_⟩
  intro x H
  have hp := angle_point hw ho H
  exact hp
where
  angle_point {x : ℝ} (hw : Q.w < 1) (ho : Q.Contains 1 (-1)) (H : Q.Contains x 0) :
      1-x < Q.s/(1+Q.c) := by
    have ht : Q.c+Q.s*(1-x) < 1 := by linarith only [(Projection.widths hw H ho).2]
    have hs : 0 < Q.s := by
      by_contra! h
      have h₀ := le_antisymm h Q.hs
      rw [h₀] at ht
      nlinarith only [Q.hcs,Q.hc,h₀,ht]
    rw [lt_div_iff₀ (by linarith only [Q.hc] : 0 < 1+Q.c)]
    apply (mul_lt_mul_iff_right₀ hs).mp
    linarith only [Q.hcs,mul_lt_mul_of_pos_right ht (show 0 < 1+Q.c by linarith only [Q.hc])]

lemma Leg.rho (p : Leg Q e d t) : e < rho := (lt_min_iff.mp p.cap).1
lemma Leg.delta (p : Leg Q e d t) : e < delta t := (lt_min_iff.mp (lt_min_iff.mp p.cap).2).1
lemma Leg.cost' (p : Leg Q e d t) : e+t < d := by linarith only [p.cost,p.e0]
lemma Leg.d0 (p : Leg Q e d t) : 0 < d := by linarith only [p.cost,p.e0,p.t0]
lemma Leg.N (p : Leg Q e d t) : N t < d := by
  linarith only [p.lower,mul_nonneg (Change.lam_pos p.t0 p.t1).le p.e0]

end SixCover.Three
