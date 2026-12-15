import SixCover.ThreeCost

/-! A frame suitable for either orientation of a gap on the upper half of a side. -/
noncomputable section
namespace SixCover.Three.Side
variable {Q A B D E C F : Square} {x y r d z : ℝ}

structure Setup (A B D E C F : Square) : Prop extends Frame A B D E C F where
  ma : A.Contains (-1) 0
  mr : B.Contains 1 0 ∨ D.Contains 1 0
  small : bot B < 1
  f₀ : F.Contains 0 (-1)
  fL : F.Contains (bot A-1) (-1)
  fR : F.Contains (1-bot B) (-1)
  dry : ¬ hits C
  fo : ¬ F.Contains 0 0
  joined : 2 ≤ top D+top E
  gap : lef A+lef E < 2

def gain (Q : Square) := max (top Q-1) 0
def excess (Q : Square) := max (rig Q-1) 0

namespace Setup
variable (p : Setup A B D E C F)
include p

lemma leg : Leg A.flipX (lef A-1) (1-bot A) (alpha A) :=
  get_leg p.a (by simpa using p.bl) (by simpa using (leftA p.bl).1)
    (by simpa [neg_sub] using (botA p.bl).1)
    ((leftA p.bl).2 _ (by norm_num) (by norm_num) p.ma) (by linarith only [bot₀ A])

lemma no_rightF (hy : 0 ≤ y) : ¬ F.Contains 1 y := by
  intro h
  linarith only [distance p.f p.f₀ h,hy,sq_nonneg y]

lemma left : C.Contains (-1) (lef A-1) ∧ C.Contains (-1) (1-lef E) := by
  apply limits (closedV C (-1)) (by linarith only [p.gap] : lef A-1 < 1-lef E)
  intro y h h'
  have hy : 0 ≤ y := p.leg.e0.trans h.le
  have hy' : y ≤ 1 := by linarith only [h',lef₀ E]
  have hn : -1 ≤ y := by linarith
  rcases p.cover (-1) y le_rfl (by norm_num) hn hy' with H|H|H|H|H|H
  · exact (h.not_ge ((leftA p.bl).2 _ hn hy' H)).elim
  · exact (no_left p.b p.br H).elim
  · exact (no_left p.d p.tr H).elim
  · exact (h'.not_ge ((leftE p.tl).2 _ hn hy' H)).elim
  · exact H
  · linarith only [distance p.f p.f₀ H,hy,sq_nonneg y]

lemma right : RightEnd C (rt C) := by
  have hclosed := (closedH A 0).union ((closedH B 0).union
    ((closedH D 0).union ((closedH E 0).union (closedH F 0))))
  have h0 : ¬ (A.Contains 0 0 ∨ B.Contains 0 0 ∨ D.Contains 0 0 ∨ E.Contains 0 0 ∨ F.Contains 0 0) := by
    rintro (H|H|H|H|H)
    · exact off_left p.a p.bl (by norm_num) le_rfl H
    · exact off_right p.b p.br (by norm_num) le_rfl H
    · exact off_right p.d p.tr (by norm_num) le_rfl H
    · exact off_left p.e p.tl (by norm_num) le_rfl H
    · exact p.fo H
  obtain ⟨x,hx,hx',HN⟩ := positive_axis hclosed h0
  have m : C.Contains x 0 := by
    rcases p.cover x 0 (by linarith) hx'.le (by norm_num) (by norm_num) with H|H|H|H|H|H
    · exact (HN (.inl H)).elim
    · exact (HN (.inr (.inl H))).elim
    · exact (HN (.inr (.inr (.inl H)))).elim
    · exact (HN (.inr (.inr (.inr (.inl H))))).elim
    · exact H
    · exact (HN (.inr (.inr (.inr (.inr H))))).elim
  refine ⟨hx.trans_le (rt_max p.center hx.le hx'.le m),rt₁ _,rt_pt p.center,?_⟩
  intro z hz h
  rcases le_total 0 z with hn|hn
  · exact rt_max p.center hn hz h
  · exact hn.trans (rt₀ _)

lemma small_right : rt C < 0.415 := by
  have h₁ : C.swap.Contains (1-lef E) (-1) := by simpa using p.left.2
  have h₂ : C.swap.Contains 0 (rt C) := by simpa using p.right.2.2.1
  exact (height (Q := C.swap) p.c h₁ h₂).trans rho_lt

lemma down : ∃ d, DownEnd C d := by
  obtain ⟨t,ht,ht',H,hm⟩ := max_on (closedV C.flipY 0)
    (by simpa using p.center : C.flipY.Contains 0 0) (by norm_num : (0:ℝ) ≤ 1)
  have h : C.Contains 0 (-t) := by simpa using H
  refine ⟨t,ht,lt_of_le_of_ne ht' ?_,h,?_⟩
  · rintro rfl
    exact p.dry ⟨_,h⟩
  · intro y hy Y
    have v := hm (-y) (by linarith) (by simpa using Y)
    linarith only [v]

lemma joined_axes (hd : DownEnd C d) : rt C+d < 1 := by
  have h : C.flipY.Contains (-1) (-(lef A-1)) := by simpa using p.left.1
  exact left_three_points (C := C.flipY) p.c p.leg.e0 p.right.1.le h
    (by simpa using p.right.2.2.1) (by simpa using hd.2.2.1)

lemma small_gain : gain E < 0.415 := by
  have h : top E-1 < 0.415 := by
    have h₁ : E.swap.Contains 1 (-1) := by simpa using p.tl
    have h₂ : E.swap.Contains 1 (top E-1) := by simpa using (topE p.tl).1
    exact (height (Q := E.swap) p.e h₁ h₂).trans rho_lt
  exact max_lt h (by norm_num)

lemma upper : 1 ≤ up D+up E+up C := by
  have h (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 1) :
      D.Contains 0 y ∨ E.Contains 0 y ∨ C.Contains 0 y := by
    rcases p.cover 0 y (by norm_num) (by norm_num) (by linarith) hy' with H|H|H|H|H|H
    · exact (off_bottom p.a p.bl (by norm_num) hy H).elim
    · exact (off_bottom p.b p.br (by norm_num) hy H).elim
    · exact .inl H
    · exact .inr (.inl H)
    · exact .inr (.inr H)
    · exact (p.fo (midV p.f₀ H (by norm_num) hy)).elim
  unfold up Adj.ver
  linarith only [Seg.cover3 (closedV D 0) (closedV E 0) (closedV C 0) h]

lemma horizontal : 1 ≤ rt B+rt D+rt C+rt F := by
  have h (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
      B.Contains x 0 ∨ D.Contains x 0 ∨ C.Contains x 0 ∨ F.Contains x 0 := by
    rcases p.cover x 0 (by linarith) hx' (by norm_num) (by norm_num) with H|H|H|H|H|H
    · exact (off_left p.a p.bl (by norm_num) hx H).elim
    · exact .inl H
    · exact .inr (.inl H)
    · exact (off_left p.e p.tl (by norm_num) hx H).elim
    · exact .inr (.inr (.inl H))
    · exact .inr (.inr (.inr H))
  unfold rt Adj.hor
  linarith only [Seg.cover4 (closedH B 0) (closedH D 0) (closedH C 0) (closedH F 0) h]

end Setup
end SixCover.Three.Side
