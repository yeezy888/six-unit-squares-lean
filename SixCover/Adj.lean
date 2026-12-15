import SixCover.AdjLengths

/-!
An adjacent pair of missing midpoints is impossible. On the six designated
unit segments the four corner squares contribute at most 0, 1, 2 and 1.
The other two contribute strictly less than one and at most one. This
argument allows both remaining squares to contain the centre, and does
not require choosing hosts for the top and right midpoints.
-/
noncomputable section
namespace SixCover
namespace Adj

variable {Q : Square}

theorem bottom_left (hw : Q.w < 1) (h : Q.Contains (-1) (-1))
    (hl : ¬ Q.Contains (-1) 0) (hb : ¬ Q.Contains 0 (-1)) :
    total Q = 0 := by
  unfold total
  rw [absent_h h hb, absent_v h hl,
    away_h (z := 0) hw h (by norm_num), away_v (z := 0) hw h (by norm_num),
    far_h (z := 1) hw h (by norm_num), far_v (z := 1) hw h (by norm_num)]
  norm_num

theorem top_right (hw : Q.w < 1) (h : Q.Contains 1 1) : total Q ≤ 2 := by
  unfold total
  rw [far_h (z := -1) hw h (by norm_num), far_v (z := -1) hw h (by norm_num)]
  linarith only [h_pair hw (show (0:ℝ)+1=1 by norm_num),
    v_pair hw (show (0:ℝ)+1=1 by norm_num)]

/-- Move the corner (1,-1) to the local origin. The local positive axes
    point up and left, respectively. -/
private theorem local_BR {x y : ℝ} (h : Q.Contains (1-y) (x-1)) :
    Inside Q.c Q.s (Q.b+Q.s+Q.c) (-Q.a-Q.w+Q.c-Q.s) Q.w x y := by
  unfold Square.Contains Inside at h
  unfold Inside
  obtain ⟨ha,hb,hc,hd⟩ := h
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem bottom_right (hw : Q.w < 1) (h : Q.Contains 1 (-1)) : total Q ≤ 1 := by
  unfold total
  rw [far_h (z := 1) hw h (by norm_num), far_v (z := -1) hw h (by norm_num),
    away_v (z := 0) hw h (by norm_num)]
  by_cases hm : Q.Contains 1 0
  · have hgrid := Chords.grid_long (e := ver Q 1) (d := 1-hor Q (-1)) (u := hor Q 0)
      Q.hc Q.hs Q.hcs hw (ver_nn Q 1) (by linarith only [hor_nn Q (-1)]) (hor_nn Q 0)
      (local_BR (by simpa using h))
      (local_BR (by simpa using start_v hm))
      (local_BR (by simpa using finish_h h))
      (local_BR (by simpa using finish_h hm))
    linarith only [hgrid]
  · rw [absent_v h hm]
    linarith only [h_pair hw (show (-1:ℝ)+1=0 by norm_num)]

theorem top_left (hw : Q.w < 1) (h : Q.Contains (-1) 1) : total Q ≤ 1 := by
  rw [← swap_total]
  exact bottom_right hw (by simpa using h)

theorem left_center (hw : Q.w < 1) (hl : Q.Contains (-1) 0) (ho : Q.Contains 0 0) :
    total Q < 1 := by
  have h := Axial.axial (b := 0) (v := 0) hw (ver_nn Q (-1)) le_rfl (hor_nn Q 0)
    hl (start_v hl) (by simpa using hl) (start_h ho) (start_v ho) (by simpa using ho)
  unfold total
  rw [away_h (z := -1) hw hl (by norm_num), away_h (z := 1) hw hl (by norm_num),
    far_v (z := 1) hw hl (by norm_num)]
  linarith only [h.2.1]

theorem floating_bottom (hw : Q.w < 1) (hb : Q.Contains 0 (-1)) : total Q ≤ 1 := by
  by_cases ho : Q.Contains 0 0
  · rw [← swap_total]
    exact (left_center (Q := Q.swap) hw (by simpa using hb) (by simpa using ho)).le
  · unfold total
    rw [away_v (z := -1) hw hb (by norm_num), away_v (z := 1) hw hb (by norm_num),
      far_h (z := 1) hw hb (by norm_num), absent_v hb ho]
    linarith only [h_pair hw (show (-1:ℝ)+1=0 by norm_num)]

end Adj

/-- Standard adjacent case. Only the lower left tile's failure to cover
    the two adjacent midpoints is needed, once their two other hosts are fixed. -/
theorem adjacent_strong {A B D E C F : Square} (p : Frame A B D E C F)
    (hC : C.Contains (-1) 0) (hF : F.Contains 0 (-1))
    (hL : ¬ A.Contains (-1) 0) (hB : ¬ A.Contains 0 (-1)) : False := by
  linarith only [Adj.total_cover p, Adj.bottom_left p.a p.bl hL hB,
    Adj.bottom_right p.b p.br, Adj.top_right p.d p.tr, Adj.top_left p.e p.tl,
    Adj.left_center p.c hC p.center, Adj.floating_bottom p.f hF]

theorem adjacent_std {A B D E C F : Square} (p : Frame A B D E C F)
    (hC : C.Contains (-1) 0) (hF : F.Contains 0 (-1))
    (hL : Free A B D E (-1) 0) (hB : Free A B D E 0 (-1))
    (ht : E.Contains 0 1 ∨ D.Contains 0 1) (hr : B.Contains 1 0 ∨ D.Contains 1 0) : False := by
  have _otherHosts := And.intro ht hr
  exact adjacent_strong p hC hF hL.1 hB.1

end SixCover
