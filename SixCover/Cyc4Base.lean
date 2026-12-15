import SixCover.Symm
import SixCover.AdjSegment
import SixCover.Chords

/-! From the four cyclic midpoint assignments to the uncovered intervals. -/
noncomputable section
namespace SixCover.Cyc4

abbrev rot (Q : Square) := Q.swap.flipY
variable {A B D E C F Q : Square}

/-- Rotate clockwise and reindex the corners. -/
theorem turn (p : Frame A B D E C F) :
    Frame (rot B) (rot D) (rot E) (rot A) (rot C) (rot F) := p.swap.flipY

structure Leg where
  e : ℝ
  d : ℝ
  u : ℝ
  en : 0 ≤ e
  es : e < 0.415
  dn : d ≤ 1
  un : 0 ≤ u
  uq : u * (2-d) < d
  cost : 4/3 * e < d-u
  low : 7/3 * e < d

namespace Leg
variable (k : Leg)
def x := 1-k.u
theorem du : k.u < k.d := by linarith [k.en, k.cost]
theorem de : k.e < k.d := by linarith [k.en, k.low]
theorem xp : 0 < k.x := by unfold x; linarith [k.du,k.dn]
theorem xl : k.x ≤ 1 := by unfold x; linarith [k.un]
theorem small (h : k.d < 0.415) : k.u < 0.64 * k.d := by
  linarith only [k.uq, k.un, mul_nonneg k.un (sub_nonneg.mpr h.le)]
theorem far (h : k.d < 0.415) : 0.73 < k.x := by
  unfold x; linarith [k.small h]
end Leg

structure Extremes (Q : Square) (k : Leg) : Prop where
  long : ∀ t : ℝ, k.e < t → t ≤ 1 → ¬ Q.Contains t (-1)
  short : ∀ t : ℝ, 0 ≤ t → t < k.d → ¬ Q.Contains (-1) (-t)
  inward : ∀ t : ℝ, 0 ≤ t → t < k.x → ¬ Q.Contains 0 (-t)

private theorem inside_local {x y : ℝ} (h : Q.Contains (x-1) (y-1)) :
    Inside Q.c Q.s (Q.a+Q.c+Q.s) (Q.b-Q.s+Q.c) Q.w x y := by
  unfold Square.Contains Inside at h
  unfold Inside
  rcases h with ⟨_,_,_,_⟩
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem select (hw : Q.w < 1) (hv : Q.Contains (-1) (-1)) (hm : Q.Contains 0 (-1)) :
    ∃ k : Leg, Extremes Q k := by
  obtain ⟨_,e,he₀,he₁,he₂,_,he,_,hemax⟩ := Seg.ends (Seg.closedH Q (-1))
    (a := 0) (b := 1) ⟨0,le_rfl,by norm_num,hm⟩
  obtain ⟨_,d,_,_,hd₀,_,hd,_,hdmax⟩ := Seg.ends (Seg.closedV Q (-1))
    (a := -1) (b := 0) ⟨-1,le_rfl,by norm_num,hv⟩
  obtain ⟨_,u,_,_,_,_,hu,_,humax⟩ := Seg.ends (Seg.closedV Q 0)
    (a := -1) (b := 0) ⟨-1,le_rfl,by norm_num,hm⟩
  have he' : 0 ≤ e := he₀.trans he₁
  have hd' : -d ≤ 1 := by linarith [(hdmax (-1) le_rfl (by norm_num) hv).2]
  have hu' : 0 ≤ 1+u := by linarith [(humax (-1) le_rfl (by norm_num) hm).2]
  obtain ⟨_,_,t,_,_,_,_,hmin,_,hut,_,_,_,htq,hdt,_,hde⟩ :=
    corner_estimate Q.hc Q.hs Q.hcs hw he' hd' hu'
      (inside_local (by simpa using hv))
      (inside_local (by convert he using 1 <;> ring))
      (inside_local (by convert hd using 1 <;> ring))
      (inside_local (by convert hu using 1 <;> ring))
  have hρ : rho < 0.415 := by
    unfold rho
    linarith [show Real.sqrt 2 < 1.415 by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]]
  have ht := (lt_div_iff₀ (show 0 < 2 - -d by linarith)).mp htq
  have hq := mul_lt_mul_of_pos_right hut (show 0 < 2 - -d by linarith)
  refine ⟨⟨e,-d,1+u,he',lt_trans (lt_min_iff.mp hmin).1 hρ,hd',hu',
    hq.trans ht,by linarith only [he',hut,hdt], hde⟩, ?_⟩
  constructor
  · intro z hz hz' hzQ
    exact (not_le.mpr hz) (hemax z (le_trans he' hz.le) hz' hzQ).2
  · intro z hz hz' hzQ
    change z < -d at hz'
    linarith only [hz',(hdmax (-z) (by linarith) (by linarith) hzQ).2]
  · intro z hz hz' hzQ
    change z < 1-(1+u) at hz'
    linarith only [hz',(humax (-z) (by linarith) (by linarith) hzQ).2]

theorem extend {f : ℝ → Prop} {l r : ℝ} (hc : IsClosed {x | f x}) (hl : l < r)
    (h : ∀ z, l < z → z < r → f z) : ∀ z, l ≤ z → z ≤ r → f z := by
  have hs : Set.Ioo l r ⊆ {x | f x} := fun z hz => h z hz.1 hz.2
  have ht := closure_minimal hs hc
  rw [closure_Ioo hl.ne] at ht
  exact fun _ ha hb => ht ⟨ha,hb⟩


def Gap (Q R : Square) (i j : Leg) : Prop :=
  ∀ t, i.e < t → t < j.d → Q.Contains t (-1) ∨ R.Contains t (-1)

def Arm (Q R : Square) (i : Leg) : Prop :=
  ∀ t, 0 ≤ t → t ≤ i.x → Q.Contains 0 (-t) ∨ R.Contains 0 (-t)

variable {i j k l : Leg}

theorem bot (p : Frame A B D E C F)
    (h₂ : B.Contains 1 0) (h₄ : E.Contains (-1) 0)
    (ha : Extremes A i) (hb : Extremes (rot B) j) :
    Gap C F i j ∧ Arm C F i := by
  constructor
  · intro t ht ht'
    have ht₀ := i.en.trans ht.le
    have ht₁ := ht'.le.trans j.dn
    rcases p.cover t (-1) (by linarith) ht₁ le_rfl (by norm_num) with h|h|h|h|h
    · exact (ha.long t ht ht₁ h).elim
    · exact (hb.short t ht₀ ht' (by simpa [rot] using h)).elim
    · exfalso
      nlinarith only [distance p.d p.tr h, sq_nonneg (1-t)]
    · exfalso
      nlinarith only [distance p.e p.tl h, sq_nonneg (-1-t)]
    · exact h
  · have inner : ∀ t, -i.x < t → t < 0 → C.Contains 0 t ∨ F.Contains 0 t := by
      intro t ht ht'
      rcases p.cover 0 t (by linarith [i.xl]) (by norm_num) (by linarith [i.xl])
          (by linarith) with h|h|h|h|h
      · exact (ha.inward (-t) (by linarith) (by linarith) (by simpa using h)).elim
      · have hh := Chords.triangle p.b p.br h₂ h
        norm_num at hh
      · exfalso
        nlinarith only [distance p.d p.tr h,ht',sq_nonneg t]
      · have hh := Chords.triangle p.e p.tl h₄ h
        norm_num at hh
      · exact h
    intro t ht ht'
    exact extend (f := fun t => C.Contains 0 t ∨ F.Contains 0 t)
      ((Seg.closedV C 0).union (Seg.closedV F 0)) (neg_lt_zero.mpr i.xp) inner
      (-t) (by linarith) (by linarith)

/-- Record only the parts of the cover necessary after removing the corner squares. -/
structure Net (C F : Square) (i j k l : Leg) : Prop where
  c : C.w < 1
  f : F.w < 1
  o : C.Contains 0 0
  b : Gap C F i j
  r : Gap (rot C) (rot F) j k
  t : Gap (rot (rot C)) (rot (rot F)) k l
  s : Gap (rot (rot (rot C))) (rot (rot (rot F))) l i
  a : Arm C F i
  d : Arm (rot C) (rot F) j
  g : Arm (rot (rot C)) (rot (rot F)) k
  h : Arm (rot (rot (rot C))) (rot (rot (rot F))) l

theorem net (p : Frame A B D E C F) (h₁ : A.Contains 0 (-1))
    (h₂ : B.Contains 1 0) (h₃ : D.Contains 0 1) (h₄ : E.Contains (-1) 0) :
    ∃ i j k l, Net C F i j k l := by
  obtain ⟨i,hi⟩ := select p.a p.bl h₁
  obtain ⟨j,hj⟩ := select (turn p).a (turn p).bl (by simpa [rot] using h₂)
  obtain ⟨k,hk⟩ := select (turn (turn p)).a (turn (turn p)).bl (by simpa [rot] using h₃)
  obtain ⟨l,hl⟩ := select (turn (turn (turn p))).a (turn (turn (turn p))).bl
    (by simpa [rot] using h₄)
  have hi' : Extremes (rot (rot (rot (rot A)))) i := by
    rcases hi with ⟨a,b,c⟩
    constructor <;> simpa [rot] using ‹_›
  obtain ⟨b,a⟩ := bot p h₂ h₄ hi hj
  obtain ⟨r,d⟩ := bot (turn p) (by simpa [rot] using h₃) (by simpa [rot] using h₁) hj hk
  obtain ⟨t,g⟩ := bot (turn (turn p)) (by simpa [rot] using h₄) (by simpa [rot] using h₂) hk hl
  obtain ⟨s,h⟩ := bot (turn (turn (turn p))) (by simpa [rot] using h₁)
    (by simpa [rot] using h₃) hl hi'
  exact ⟨i,j,k,l,p.c,p.f,p.center,b,r,t,s,a,d,g,h⟩

namespace Net
variable (p : Net C F i j k l)
include p

theorem turn : Net (rot C) (rot F) j k l i := by
  exact ⟨p.c,p.f,by simpa [rot] using p.o,p.r,p.t,p.s,
    by simpa [Gap,rot] using p.b,p.d,p.g,p.h,by simpa [Arm,rot] using p.a⟩

theorem p1 : C.Contains 0 (-i.x) ∨ F.Contains 0 (-i.x) := p.a i.x i.xp.le le_rfl
theorem p2 : C.Contains j.x 0 ∨ F.Contains j.x 0 := by simpa [rot] using p.turn.p1
theorem p3 : C.Contains 0 k.x ∨ F.Contains 0 k.x := by simpa [rot] using p.turn.turn.p1
theorem p4 : C.Contains (-l.x) 0 ∨ F.Contains (-l.x) 0 := by simpa [rot] using p.turn.turn.turn.p1
theorem axis : ∀ t, -l.x ≤ t → t ≤ j.x → C.Contains t 0 ∨ F.Contains t 0 := by
  intro t ht ht'
  rcases le_total 0 t with hn|hn
  · simpa [rot] using p.d t hn ht'
  · simpa [rot] using p.h (-t) (neg_nonneg.mpr hn) (by linarith)

end Net
end SixCover.Cyc4
