import SixCover.OppSlice

/-! Upper half of the configuration with opposite missing midpoints. -/
noncomputable section
namespace SixCover.Opp
open Three
variable {A B D E C F Q : Square} {l u r t : ℝ}

structure Slice (C : Square) (l u : ℝ) : Prop where
  l0 : 0 ≤ l
  l1 : l ≤ 1
  u0 : 0 ≤ u
  u1 : u ≤ 1
  pl : C.Contains (-1) l
  pu : C.Contains 0 u
  ml : ∀ y, y ≤ 1 → C.Contains (-1) y → y ≤ l
  mu : ∀ y, y ≤ 1 → C.Contains 0 y → y ≤ u

lemma slice (hC : C.Contains (-1) 0) (ho : C.Contains 0 0) :
    ∃ l u, Slice C l u := by
  obtain ⟨l,h,k,w,z⟩ := max_on (closedV C (-1)) hC (by norm_num : (0:ℝ) ≤ 1)
  obtain ⟨u,a,b,c,d⟩ := max_on (closedV C 0) ho (by norm_num : (0:ℝ) ≤ 1)
  exact ⟨l,u,h,k,a,b,w,c,z,d⟩

lemma exclude (hw : D.w < 1) (h : D.Contains 1 1) (k : D.Contains 0 u)
    (hu : r+u < 1) (hr : 0 ≤ r) (hu₀ : 0 ≤ u) : ¬ D.Contains r 0 := by
  intro z
  have e : D.c+D.s*(1-u) < 1 := by linarith only [(Projection.widths hw h k).1]
  have f : D.c*(1-r)+D.s < 1 := by linarith only [(Projection.widths hw h z).1]
  have hc : D.c < 1 := by linarith only [e,mul_nonneg D.hs (show 0 ≤ 1-u by linarith)]
  have hs : D.s < 1 := by linarith only [f,mul_nonneg D.hc (show 0 ≤ 1-r by linarith)]
  have i := mul_lt_mul_of_pos_left (show 0 < 1-D.s by linarith) (show 0 < 1-D.c by linarith)
  linarith only [mul_le_mul_of_nonneg_left e.le D.hc,mul_le_mul_of_nonneg_left f.le D.hs,
    D.hcs,i,mul_nonneg (mul_nonneg D.hc D.hs) (show 0 ≤ 1-u-r by linarith)]

lemma bound (hw : Q.w < 1) (h : Q.Contains 1 1) (k : Q.Contains 1 (1-l))
    (hu : u ≤ 1) (w : Q.Contains 0 u) (z : Q.Contains 0 (1-t)) : l < t+q u :=
  Right.local_bound (C:=localTR Q) hw hu (by simpa using h) (by simpa using k)
    (by simpa using z) (by simpa using w)

lemma axial_lt (p : Frame A B D E C F) (hC : C.Contains (-1) 0) (s : Slice C l u)
    (hr : 0 ≤ r) (hpr : C.Contains r 0) : l+r+u < 1 := by
  simpa using (Axial.axial (b:=0) (v:=0) p.c s.l0 le_rfl hr hC s.pl
    (by simpa using hC) hpr s.pu (by simpa using p.center)).2.1

lemma half (p : Frame A B D E C F)
    (hC : C.Contains (-1) 0) (hF : F.Contains 1 0)
    (hL : Free A B D E (-1) 0) (hR : Free A B D E 1 0)
    (ht : E.Contains 0 1 ∨ D.Contains 0 1)
    (s : Slice C l u) (hr : 0 ≤ r) (hpr : C.Contains r 0) :
    rig D ≤ J l u ∧ ¬ D.Contains r 0 := by
  have sum := axial_lt p hC s hr hpr
  have hel : E.Contains (-1) l := by
    refine midV (leftE p.tl).1 p.tl ?_ s.l1
    by_contra! hl
    obtain ⟨y,hy,hz⟩ := exists_between hl
    have h0 := s.l0.trans hy.le
    have h1 : y ≤ 1 := by linarith only [hz,lef₀ E]
    rcases p.cover (-1) y le_rfl (by norm_num) (by linarith) h1 with h|h|h|h|h|h
    · exact hL.1 (midV p.bl h (by norm_num) h0)
    · exact no_left p.b p.br h
    · exact no_left p.d p.tr h
    · exact hz.not_ge ((leftE p.tl).2 y (by linarith) h1 h)
    · exact hy.not_ge (s.ml y h1 h)
    · exact no_left p.f hF h
  have line (y : ℝ) (hy : u < y) (hz : y ≤ 1) : D.Contains 0 y ∨ E.Contains 0 y := by
    have h0 := s.u0.trans hy.le
    rcases p.cover 0 y (by norm_num) (by norm_num) (by linarith) hz with h|h|h|h|h|h
    · exact (off_bottom p.a p.bl (by norm_num) h0 h).elim
    · exact (off_bottom p.b p.br (by norm_num) h0 h).elim
    · exact .inl h
    · exact .inr h
    · exact (hy.not_ge (s.mu y hz h)).elim
    · exact (floating p hC hF hL hR y h0 hz h).elim
  rcases ht with ht|ht
  · have leg := get_leg (Q:=E.swap) (e:=0) (d:=l) p.e (by simpa using p.tl)
      (by simpa using ht) (by simpa using hel) le_rfl s.l1
    let t := E.swap.s/(1+E.swap.c)
    have tq : t < q l := leg.tq
    have htu : u < 1-t := by linarith only [sum,tq,qle s.l0 s.l1,hr]
    obtain ⟨k,w⟩ := limits (closedV D 0) htu (by
      intro y hy hz
      apply (line y hy (by linarith only [hz,show 0 < t from leg.t0])).resolve_right
      intro h
      exact (show 1-y < t from leg.axis y (by simpa using h)).not_ge (by linarith))
    exact ⟨le_max_of_le_left (by linarith only [tq,bound p.d p.tr (rightD p.tr).1 s.u1 k w]),
      exclude p.d p.tr k (by linarith only [sum,s.l0]) hr s.u0⟩
  · refine ⟨?_,miss_middle p.d p.tr ht (by norm_num)⟩
    have leg := get_leg (Q:=D.flipX.swap) (e:=0) (d:=1-rig D) p.d (by simpa using p.tr)
      (by simpa using ht) (by simpa using (rightD p.tr).1) le_rfl (by linarith only [rig₀ D])
    let t := D.flipX.swap.s/(1+D.flipX.swap.c)
    have tr : rig D < q (1-t) := by
      rw [show q (1-t) = g t by unfold q g; rw [show 2-(1-t) = 1+t by ring]]
      have a : 1-(1-rig D) < g t-lam t*0 := leg.upper
      linarith only [a]
    rcases le_or_gt (1-t) u with hu|hu
    · exact le_max_of_le_left (by linarith only [q0 s.l0 s.l1,tr,qmono hu s.u1])
    obtain ⟨k,w⟩ := limits (closedV E 0) hu (by
      intro y hy hz
      apply (line y hy (by linarith only [hz,show 0 < t from leg.t0])).resolve_left
      intro h
      exact (show 1-y < t from leg.axis y (by simpa using h)).not_ge (by linarith))
    have i := bound (Q:=E.flipX) (l:=1-l) (t:=t) p.e (by simpa using p.tl)
      (by simpa using hel) s.u1 (by simpa using k) (by simpa using w)
    exact le_max_of_le_right (tr.le.trans (qmono (by linarith only [i])
      (by linarith only [sum,hr,qle s.u0 s.u1])))

end SixCover.Opp
