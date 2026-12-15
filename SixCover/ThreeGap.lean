import SixCover.ThreeJoined

/-! Local gap estimates, including the handoff along the lower vertical axis. -/
noncomputable section
namespace SixCover.Three
variable {Q A B D E C F : Square} {x y r d z h T : ℝ}

lemma down_transfer (p : Frame A B D E C F) (hm : A.Contains (-1) 0)
    (hd : DownEnd C d) (hrd : r+d < 1) (hb : B.Contains 1 0 ∨ B.Contains r 0) :
    F.Contains 0 (-d) := by
  have hB : ¬ B.Contains 0 (-d) := by
    intro k
    rcases hb with H|H
    · exact miss_axis p.b p.br H (by norm_num) k
    have h₁ : B.c+B.s*(1-r) < 1 := by linarith only [(Projection.widths p.b H p.br).2]
    have h₂ : B.s+B.c*(1-d) < 1 := by linarith only [(Projection.widths p.b k p.br).2]
    have hs : 0 < B.s := by
      by_contra! hn
      have hs₀ := le_antisymm hn B.hs
      rw [hs₀] at h₁
      nlinarith only [B.hcs,B.hc,hs₀,h₁]
    have hc : 0 < B.c := by
      by_contra! hn
      have hc₀ := le_antisymm hn B.hc
      rw [hc₀] at h₂
      nlinarith only [B.hcs,B.hs,hc₀,h₂]
    have hp := mul_nonneg (show 0 ≤ 1-B.c by nlinarith only [B.hcs,sq_nonneg B.s])
      (show 0 ≤ 1-B.s by nlinarith only [B.hcs,sq_nonneg B.c])
    linarith only [mul_lt_mul_of_pos_left h₁ hc,mul_lt_mul_of_pos_left h₂ hs,
      mul_lt_mul_of_pos_left hrd (mul_pos hc hs),hp,B.hcs]
  have cov (y : ℝ) (hy : -1 < y) (hy' : y < -d) : B.Contains 0 y ∨ F.Contains 0 y := by
    have hy₀ : y ≤ 0 := by linarith only [hy',hd.1]
    rcases p.cover 0 y (by norm_num) (by norm_num) hy.le (by linarith) with k|k|k|k|k|k
    · exact (miss_axis p.a p.bl hm (by norm_num) k).elim
    · exact .inl k
    · exact (off_top p.d p.tr (by norm_num) hy₀ k).elim
    · exact (off_top p.e p.tl (by norm_num) hy₀ k).elim
    · exact (hy'.not_ge (hd.2.2.2 y hy.le k)).elim
    · exact .inr k
  exact (limits ((closedV B 0).union (closedV F 0)) (by linarith only [hd.2.1] : -1 < -d)
    cov).2.resolve_left hB

namespace Base
variable (p : Base A B D E C F)
include p

lemma asFrame (hc : C.Contains 0 0) : Frame A B D E C F :=
  ⟨p.a,p.b,p.d,p.e,p.c,p.f,p.bl,p.br,p.tr,p.tl,hc,p.cover⟩

lemma center_low (hf : low F) : C.Contains 0 0 := by
  rcases p.cover 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) with k|k|k|k|k|k
  · exact (p.noA k).elim
  · exact (off_right p.b p.br (by norm_num) le_rfl k).elim
  · exact (off_right p.d p.tr (by norm_num) le_rfl k).elim
  · exact (p.noE k).elim
  · exact k
  · exact (lt_irrefl _ (hf _ _ k)).elim

lemma top_ends (ht : top D + top E < 2) : C.Contains (top E-1) 1 ∧ C.Contains (1-top D) 1 := by
  apply limits (closedH C 1) (by linarith)
  intro x hx hx'
  have hl : -1 ≤ x := by linarith only [top₀ E,hx]
  have hr : x ≤ 1 := by linarith only [top₀ D,hx']
  rcases p.cover x 1 hl hr (by norm_num) le_rfl with H|H|H|H|H|H
  · exact (no_above p.a p.bl H).elim
  · exact (no_above p.b p.br H).elim
  · linarith only [(topD p.tr).2 _ hl hr H,hx']
  · linarith only [(topE p.tl).2 _ hl hr H,hx]
  · exact H
  · exact (no_above p.f p.bottom H).elim

lemma no_sideF (h : 0 ≤ y) (hx : x^2 = 1) : ¬ F.Contains x y := by
  intro H
  linarith only [distance p.f H p.bottom,h,hx,sq_nonneg y]

lemma left_ends (hl : lef A+lef E < 2) :
    C.Contains (-1) (lef A-1) ∧ C.Contains (-1) (1-lef E) := by
  apply limits (closedV C (-1)) (by linarith)
  intro y hy hy'
  have ha : -1 ≤ y := by linarith only [lef₀ A,hy]
  have hb : y ≤ 1 := by linarith only [lef₀ E,hy']
  rcases p.cover (-1) y le_rfl (by norm_num) ha hb with H|H|H|H|H|H
  · linarith only [(leftA p.bl).2 _ ha hb H,hy]
  · exact (no_left p.b p.br H).elim
  · exact (no_left p.d p.tr H).elim
  · linarith only [(leftE p.tl).2 _ ha hb H,hy']
  · exact H
  · exact (p.no_sideF (p.legA.e0.trans hy.le) (by norm_num) H).elim

lemma top_gap (hc : C.Contains 0 0) (ht : top D + top E < 2) :
    C.Contains (top E-1) 1 ∧ C.Contains (1-top D) 1 ∧ 2 ≤ lef A + lef E ∧ low F := by
  obtain ⟨hx,hx'⟩ := p.top_ends ht
  have hl : 2 ≤ lef A + lef E := by
    by_contra! hn
    have H := (p.left_ends hn).1
    have k := Chords.triangle p.c hc hx' H
    simp only [sub_zero,mul_one] at k
    have H₁ : 0 ≤ 1-top D := by linarith only [ht,p.legE.e0]
    linarith only [k,le_abs_self ((1-top D)*(lef A-1)- -1),
      mul_nonneg H₁ p.legA.e0]
  refine ⟨hx,hx',hl,?_⟩
  apply p.below_of_miss
  intro H
  have hm : mid C ≤ 1-((1-top D)-(top E-1)) := by
    have h₁ : C.Contains (top E-1) (0+1) := by simpa using hx
    have h₂ : C.Contains (1-top D) (0+1) := by simpa using hx'
    have h₀ := Chords.horizontal p.c hc hc h₁ h₂
    apply mid_bound (by linarith only [h₀])
    intro x y _ _ _ X Y
    linarith only [Chords.horizontal p.c X Y h₁ h₂]
  have hT : 0 ≤ 1-top D := by linarith only [ht,p.legE.e0]
  have hD := p.midD' hT (by linarith)
  have e := (p.left_data hl).2.2.2
  linarith only [hm,hD,p.cover_mid,p.midF H,p.costB,p.midA,p.legA.cost,e,
    p.legE.t0,le_max_right (rig B-1) 0]

lemma handoff (hf : low F) (hr : RightEnd C r) (hd : DownEnd C d)
    (hrd : r+d < 1) (ht : 1-top D < 1-r) : F.Contains 0 (-d) := by
  refine down_transfer (p.asFrame (p.center_low hf)) p.ma hd hrd ?_
  rcases p.mr with h|h
  · exact .inl h
  have hD := p.legD h
  have hlt : alpha D < 1-r := hD.tq.trans_le ((qle hD.d0.le hD.d1).trans ht.le)
  refine .inr (limits (closedH B 0) (by linarith only [hlt] : r < 1-alpha D) ?_).1
  intro x hx hx'
  apply (p.rightCover hf hr hx (by linarith only [hx',hD.t0])).resolve_right
  intro H
  linarith only [hx',hD.axis x (by simpa using H)]

end Base
end SixCover.Three
