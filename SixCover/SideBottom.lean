import SixCover.ThreeCost

/-! The bottom-edge loss in the upper vertical gap case. -/
noncomputable section
namespace SixCover.Three.Side

variable {A B D E C F : Square} {r d e b : ℝ}

/-- If the bottom square misses the horizontal axis, the right bottom
corner must meet that axis at the end of the central reach, unless it
already contains the side midpoint. -/
private lemma reaches (p : Frame A B D E C F)
    (hb : B.Contains 1 0 ∨ D.Contains 1 0)
    (hr : RightEnd C r) (hre : r+e < 1) (ht : 1-e ≤ top D)
    (hf : ¬ ∃ x, F.Contains x 0) : B.Contains 1 0 ∨ B.Contains r 0 := by
  rcases hb with h|h
  · exact .inl h
  right
  have h₁ : r < 1 := by
    rcases hr.2.1.eq_or_lt with h'|h'
    · have v := Chords.horizontal p.d h h
        (show D.Contains (1-top D) (0+1) by simpa using (topD p.tr).1)
        (show D.Contains 1 (0+1) by simpa using p.tr)
      linarith only [v,ht,hre,h']
    · exact h'
  refine (limits (closedH B 0) (lt_min h₁ (show r < 1-e by linarith)) ?_).1
  intro x hx hx'
  obtain ⟨hx₁,hx₂⟩ := lt_min_iff.mp hx'
  have hx₀ := (hr.1.trans hx).le
  rcases p.cover x 0 (by linarith only [hx₀]) hx₁.le (by norm_num) (by norm_num)
    with k|k|k|k|k|k
  · exact (off_left p.a p.bl (by norm_num) hx₀ k).elim
  · exact k
  · have v := Chords.horizontal p.d k h
      (show D.Contains (1-top D) (0+1) by simpa using (topD p.tr).1)
      (show D.Contains 1 (0+1) by simpa using p.tr)
    linarith only [v,ht,hx₂]
  · exact (off_left p.e p.tl (by norm_num) hx₀ k).elim
  · exact (hx.not_ge (hr.2.2.2 x hx₁.le k)).elim
  · exact (hf ⟨_,k⟩).elim

/-- The diameter alone bounds the length by 17/12. Multiply that
bound by d and use the triangle estimate for the remaining height. -/
private lemma height_cost (hw : F.w < 1)
    (hL : F.Contains (bot A-1) (-1)) (hR : F.Contains (1-bot B) (-1))
    (hd : 0 ≤ d) (h : F.Contains 0 (-d)) :
    1-bot A < bot B+17/12*d := by
  have k := Chords.triangle hw hL hR h
  rw [div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2)] at k
  have u := (abs_lt.mp k).2
  have v : 2-bot A-bot B < 17/12 := by
    linarith only [distance hw hR hL,sq_nonneg (2-bot A-bot B-17/12)]
  linarith only [u,mul_le_mul_of_nonneg_right v.le hd]

theorem cost (p : Frame A B D E C F) (hm : A.Contains (-1) 0)
    (hb : B.Contains 1 0 ∨ D.Contains 1 0) (hF : F.Contains 0 (-1))
    (hL : F.Contains (bot A-1) (-1)) (hR : F.Contains (1-bot B) (-1))
    (hr : RightEnd C r) (hd : DownEnd C d) (hrd : r+d < 1)
    (hre : r+e < 1) (ht : 1-e ≤ top D)
    (hS : bot B ≤ r+e+mid F-4/3*b) (ha : bot A < 1) :
    4/3*b ≤ r+e ∧ 1-bot A < r+e-4/3*b+17/12*d := by
  by_cases hf : ∃ x, F.Contains x 0
  · obtain ⟨x,hx⟩ := hf
    have h : x^2 < 1 := by linarith only [distance p.f hx hF]
    obtain ⟨l,v,_,_,_,L,R,eq,_⟩ := Seg.ends (closedH F 0)
      ⟨x,(by nlinarith only [h] : -1 ≤ x),(by nlinarith only [h] : x ≤ 1),hx⟩
    have v' := Chords.horizontal p.f hL hR
      (show F.Contains l (-1+1) by simpa using L)
      (show F.Contains v (-1+1) by simpa using R)
    unfold mid hor at hS
    constructor <;> linarith only [v',eq,hS,ha,hd.1]
  · rw [mid_zero (fun x _ _ k => hf ⟨x,k⟩)] at hS
    have h := down_transfer p hm hd hrd (reaches p hb hr hre ht hf)
    constructor
    · linarith only [hS,bot₀ B]
    · linarith only [height_cost p.f hL hR hd.1 h,hS]

end SixCover.Three.Side
