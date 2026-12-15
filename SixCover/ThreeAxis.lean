import SixCover.ThreeBelow

/-! Central reaches and the two right corners. -/
noncomputable section
namespace SixCover.Three
variable {Q A B D E C F : Square} {x y r d z h T : ℝ}

lemma qmono {s t : ℝ} (hst : s ≤ t) (ht : t ≤ 1) : q s ≤ q t := by
  unfold q
  rw [div_le_div_iff₀ (by linarith : 0 < 2-s) (by linarith : 0 < 2-t)]
  linarith only [hst]

lemma qle {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) : q s ≤ s := by
  unfold q
  rw [div_le_iff₀ (by linarith : 0 < 2-s)]
  nlinarith only [hs,hs']

lemma dmono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < 1) : delta s ≤ delta t := by
  unfold delta
  rw [div_le_div_iff₀ (by nlinarith : 0 < 1-s^2) (by nlinarith : 0 < 1-t^2)]
  nlinarith only [hs,hst]

def RightEnd (C : Square) (r : ℝ) :=
  0 < r ∧ r ≤ 1 ∧ C.Contains r 0 ∧ ∀ x, x ≤ 1 → C.Contains x 0 → x ≤ r

def DownEnd (C : Square) (d : ℝ) :=
  0 ≤ d ∧ d < 1 ∧ C.Contains 0 (-d) ∧ ∀ y, -1 ≤ y → C.Contains 0 y → -d ≤ y

namespace Base
variable (p : Base A B D E C F)
include p

lemma down (hc : C.Contains 0 0) : ∃ d, DownEnd C d := by
  obtain ⟨t,ht,ht',H,hm⟩ := max_on (closedV C.flipY 0)
    (by simpa using hc : C.flipY.Contains 0 0) (by norm_num : (0:ℝ) ≤ 1)
  have h : C.Contains 0 (-t) := by simpa using H
  refine ⟨t,ht,lt_of_le_of_ne ht' ?_,h,?_⟩
  · rintro rfl
    exact p.dry ⟨_,h⟩
  · intro y hy Y
    have v := hm (-y) (by linarith) (by simpa using Y)
    linarith only [v]

lemma rightEnd (hf : ¬ F.Contains 0 0) : ∃ r, RightEnd C r := by
  have hclosed := (closedH A 0).union ((closedH B 0).union
    ((closedH D 0).union ((closedH E 0).union (closedH F 0))))
  have h0 : ¬ (A.Contains 0 0 ∨ B.Contains 0 0 ∨ D.Contains 0 0 ∨ E.Contains 0 0 ∨ F.Contains 0 0) := by
    rintro (H|H|H|H|H)
    · exact p.noA H
    · exact off_right p.b p.br (by norm_num) le_rfl H
    · exact off_right p.d p.tr (by norm_num) le_rfl H
    · exact p.noE H
    · exact hf H
  obtain ⟨x,hx,hx',HN⟩ := positive_axis hclosed h0
  have m : C.Contains x 0 := by
    rcases p.cover x 0 (by linarith) hx'.le (by norm_num) (by norm_num) with H|H|H|H|H|H
    · exact (HN (.inl H)).elim
    · exact (HN (.inr (.inl H))).elim
    · exact (HN (.inr (.inr (.inl H)))).elim
    · exact (HN (.inr (.inr (.inr (.inl H))))).elim
    · exact H
    · exact (HN (.inr (.inr (.inr (.inr H))))).elim
  obtain ⟨t,ht,ht',H,hm⟩ := max_on (closedH C 0) m hx'.le
  exact ⟨t,hx.trans_le ht,ht',H,hm⟩

lemma leftEnd (hf : low F) : ∃ l, 1-alpha A < l ∧ l ≤ 1 ∧ C.Contains (-l) 0 := by
  let t := min (alpha A) (1-A.w)/2
  have ht : 0 < t := half_pos (lt_min p.legA.t0 (sub_pos.mpr p.a))
  have ht₁ : t ≤ alpha A := by
    unfold t
    linarith only [p.legA.t0,min_le_left (alpha A) (1-A.w)]
  have ht₂ : t < 1-A.w := by
    unfold t
    linarith only [p.a,min_le_right (alpha A) (1-A.w)]
  let l := 1-alpha A+t
  have hl : 0 < l := by unfold l; linarith only [p.legA.t1,ht]
  have hl' : l ≤ 1 := by unfold l; linarith
  refine ⟨l,by unfold l; linarith,hl',?_⟩
  rcases p.cover (-l) 0 (by linarith) (by linarith) (by norm_num) (by norm_num)
    with H|H|H|H|H|H
  · have he : A.c*alpha A = 1-A.s := by
      unfold alpha
      rw [← mul_div_assoc,div_eq_iff (by linarith only [A.hs] : 1+A.s ≠ 0)]
      linarith only [A.hcs]
    have hc : A.c ≤ 1 := by nlinarith only [A.hcs,sq_nonneg A.s]
    unfold l at H
    linarith only [he,H.2.1,p.bl.1,ht₂,mul_le_mul_of_nonneg_right hc ht.le]
  · exact (off_right p.b p.br (by norm_num) (by linarith) H).elim
  · exact (off_right p.d p.tr (by norm_num) (by linarith) H).elim
  · exact (p.noE H).elim
  · exact H
  · exact (lt_irrefl _ (hf _ _ H)).elim

lemma rightCover (hf : low F) (hr : RightEnd C r) (hx : r < x) (hx' : x ≤ 1) :
    B.Contains x 0 ∨ D.Contains x 0 := by
  have hx₀ := hr.1.trans hx
  rcases p.cover x 0 (by linarith) hx' (by norm_num) (by norm_num) with k|k|k|k|k|k
  · exact (off_left p.a p.bl (by norm_num) hx₀.le k).elim
  · exact .inl k
  · exact .inr k
  · exact (p.noE k).elim
  · exact (hx.not_ge (hr.2.2.2 x hx' k)).elim
  · exact (lt_irrefl _ (hf _ _ k)).elim

lemma right_endpoints (hf : low F) (hr : RightEnd C r) (ht : 1-T ≤ top D)
    (ht' : T < 1-r) : Right.Endpoints T r (bot B) := by
  by_cases H : D.Contains 1 0
  · have u := (p.legD H).tq.trans_le (qmono (show 1-top D ≤ T by linarith only [ht])
      (by linarith only [ht',hr.1]))
    refine .inl ⟨alpha D,u,?_⟩
    intro h
    have hc (x : ℝ) (hx : r < x) (hx' : x < 1-alpha D) : B.Contains x 0 := by
      refine (p.rightCover hf hr hx (by linarith only [hx',(p.legD H).t0])).resolve_right ?_
      intro k
      linarith only [hx',(p.legD H).axis x (by simpa using k)]
    obtain ⟨k,v⟩ := limits (closedH B 0) (by linarith : r < 1-alpha D) hc
    exact ⟨localBR B,p.b,by simpa using p.br,by simpa using (botB p.br).1,
      by simpa using v,by simpa using k⟩
  · have u := p.legB (p.mr.resolve_right H)
    have hq : bot B < q (1-beta B) := by
      have hq' : q (1-beta B) = g (beta B) := by
        unfold q g
        rw [show 2-(1-beta B) = 1+beta B by ring]
      rw [hq']
      linarith only [u.upper,mul_nonneg (Change.lam_pos u.t0 u.t1).le u.e0]
    refine .inr ⟨beta B,u.t0.le,hq,?_⟩
    intro h
    have hc (x : ℝ) (hx : r < x) (hx' : x < 1-beta B) : D.Contains x 0 := by
      refine (p.rightCover hf hr hx (by linarith only [hx',u.t0])).resolve_left ?_
      intro k
      linarith only [hx',u.axis x k]
    obtain ⟨k,v⟩ := limits (closedH D 0) (by linarith : r < 1-beta B) hc
    have he : D.Contains T 1 := midH (topD p.tr).1 p.tr (by linarith) (by linarith only [ht',hr.1])
    exact ⟨(localTR D).swap,p.d,by simpa using p.tr,by simpa using he,
      by simpa using v,by simpa using k⟩

lemma down_cover (hd : DownEnd C d) (hy : -1 ≤ y) (hy' : y < -d) :
    B.Contains 0 y ∨ F.Contains 0 y := by
  have hy₀ : y ≤ 0 := by linarith only [hy',hd.1]
  rcases p.cover 0 y (by norm_num) (by norm_num) hy (by linarith) with k|k|k|k|k|k
  · exact (p.noA k).elim
  · exact .inl k
  · exact (off_top p.d p.tr (by norm_num) hy₀ k).elim
  · exact (off_top p.e p.tl (by norm_num) hy₀ k).elim
  · exact (hy'.not_ge (hd.2.2.2 y hy k)).elim
  · exact .inr k

lemma down_first (hd : DownEnd C d) (h : B.Contains 1 0) : F.Contains 0 (-d) := by
  refine (limits (closedV F 0) (by linarith only [hd.2.1] : -1 < -d) ?_).2
  intro y hy hy'
  exact (p.down_cover hd hy.le hy').resolve_left (miss_axis p.b p.br h (by norm_num))

end Base
end SixCover.Three
