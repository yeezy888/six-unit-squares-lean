import SixCover.Cyc4Gaps
import SixCover.AdjCover

/-! Comparisons using only the horizontal midline and the opposite boundary chords. -/
noncomputable section
namespace SixCover.Cyc4
variable {C F Q R : Square} {i j k l : Leg} {a b : ℝ}

def span (Q : Square) (a b : ℝ) := Seg.len (fun t => Q.Contains t 0) a b

theorem bottom_chord (hw : Q.w < 1) (h : Ends Q i j) :
    j.d-i.e+span Q a b ≤ 1 := by
  unfold span
  by_cases hh : ∃ t, a ≤ t ∧ t ≤ b ∧ Q.Contains t 0
  · obtain ⟨x,y,_,_,_,hx,hy,he,_⟩ := Seg.ends (Seg.closedH Q 0) hh
    have hc := Chords.horizontal hw h.1 h.2 (d := x) (e := y)
      (by simpa using hx) (by simpa using hy)
    rw [he]
    exact hc.le
  · push Not at hh
    rw [Seg.empty hh]
    linarith [i.en,j.dn]

theorem top_chord (hw : Q.w < 1) (h : Ends (rot (rot Q)) i j) :
    j.d-i.e+span Q a b ≤ 1 := by
  unfold span
  by_cases hh : ∃ t, a ≤ t ∧ t ≤ b ∧ Q.Contains t 0
  · obtain ⟨x,y,_,_,_,hx,hy,he,_⟩ := Seg.ends (Seg.closedH Q 0) hh
    have hc := Chords.horizontal hw hx hy (d := -j.d) (e := -i.e)
      (by simpa [rot] using h.2) (by simpa [rot] using h.1)
    rw [he]
    linarith only [hc]
  · push Not at hh
    rw [Seg.empty hh]
    linarith [i.en,j.dn]

private theorem width_bound {c s d : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) (hcs : c^2+s^2=1)
    (hd : s ≤ c) (h : c+s-1 < c*(k.u+l.u)) (hw : c*d < 1) :
    d < 1 + 5/7 * (k.u+l.u) := by
  have hc0 : 0 < c := by
    by_contra! hn
    have e : c = 0 := by linarith
    have f : s = 0 := by linarith
    rw [e,f] at hcs
    norm_num at hcs
  apply (mul_lt_mul_iff_right₀ hc0).mp
  linarith only [loss hc hs hcs hd,h,hw]

/-- A square covering the upper and left axial endpoints has small horizontal span.
The estimate is uniform in its angle, including an axis-parallel square. -/
theorem cross_chord (hw : Q.w < 1) (hk : Q.Contains 0 k.x) (hl : Q.Contains (-l.x) 0) :
    span Q a b ≤ 1 + 5/7 * (k.u+l.u) := by
  unfold span
  by_cases hh : ∃ t, a ≤ t ∧ t ≤ b ∧ Q.Contains t 0
  · obtain ⟨x,y,_,_,_,hx,hy,he,_⟩ := Seg.ends (Seg.closedH Q 0) hh
    rw [he]
    have h₀ : Q.c+Q.s-1 < Q.s*k.u+Q.c*l.u := by
      have h := (Projection.widths hw hk hl).1
      unfold Leg.x at h
      linarith only [h]
    rcases le_total Q.s Q.c with hs|hc
    · apply le_of_lt
      apply width_bound Q.hc Q.hs Q.hcs hs
      · linarith only [h₀,mul_nonneg (sub_nonneg.mpr hs) k.un]
      · linarith only [(Projection.widths hw hy hx).1]
    · apply le_of_lt
      apply width_bound Q.hs Q.hc (by rw [add_comm,Q.hcs]) hc
      · linarith only [h₀,mul_nonneg (sub_nonneg.mpr hc) l.un]
      · linarith only [(Projection.widths hw hx hy).2]
  · push Not at hh
    rw [Seg.empty hh]
    linarith [k.un,l.un]

/-- Two opposite gaps. Empty and degenerate midline intersections are included. -/
theorem opposite (hq : Q.w < 1) (hr : R.w < 1)
    (axis : ∀ t, -l.x ≤ t → t ≤ j.x → Q.Contains t 0 ∨ R.Contains t 0)
    (b : Ends Q i j) (t : Ends (rot (rot R)) k l)
    (r : k.d ≤ j.e) (s : i.d ≤ l.e) : False := by
  have hc : j.x - -l.x ≤ span Q (-l.x) j.x + span R (-l.x) j.x :=
    Seg.cover2 (Seg.closedH Q 0) (Seg.closedH R 0) axis
  unfold Leg.x at hc
  linarith only [hc,bottom_chord (a := -(1-l.u)) (b := 1-j.u) hq b,
    top_chord (a := -(1-l.u)) (b := 1-j.u) hr t,r,s,j.cost,l.cost,
    i.de,k.de,l.en,j.en]


/-- One gap or two adjacent gaps. A bottom chord and the horizontal midline
suffice because one of the squares must contain both upper and left axial endpoints. -/
theorem adjacent (hq : Q.w < 1) (hr : R.w < 1)
    (axis : ∀ t, -l.x ≤ t → t ≤ j.x → Q.Contains t 0 ∨ R.Contains t 0)
    (hk : R.Contains 0 k.x)
    (gap : Gap Q R i j) (hg : i.e < j.d)
    (left : Gap (rot (rot (rot Q))) (rot (rot (rot R))) l i)
    (alone : Hit Q i j → ¬ Hit (rot (rot (rot Q))) l i)
    (r : k.d ≤ j.e) (t : l.d ≤ k.e) : False := by
  have ks := k.small (r.trans_lt j.es)
  have ls := l.small (t.trans_lt k.es)
  have hn : ¬ Hit R i j := by
    rintro ⟨z,_,_,hz⟩
    linarith [high hr hz hk,k.far (r.trans_lt j.es)]
  have hb := gap.ends hg hn
  have hl : R.Contains (-l.x) 0 := by
    rcases axis (-l.x) le_rfl (by linarith [l.xp,j.xp]) with hq'|hr'
    · have hd : 1 < j.d+l.x := by
        unfold Leg.x
        linarith [j.de,l.du,k.de]
      exfalso
      nlinarith only [distance hq hb.2 hq',hd,sq_nonneg (j.d+l.x-1)]
    · exact hr'
  have hu : i.d < 0.64 * j.e := by
    rcases le_or_gt i.d l.e with h|h
    · linarith only [h,l.de,t,k.low,r,k.en]
    · have hleft := (left.swap.ends h (alone ((gap.hit hg).resolve_right hn))).2
      simp only [rot,Square.flipY_mem,Square.swap_mem,neg_neg] at hleft
      have hd : i.d < k.u := by
        by_contra! hdi
        have ht : 1 ≤ i.d+k.x := by unfold Leg.x; linarith
        nlinarith only [distance hr hleft hk,ht,sq_nonneg (i.d+k.x-1)]
      linarith only [hd,ks,r]
  have hc : j.x - -l.x ≤ span Q (-l.x) j.x + span R (-l.x) j.x :=
    Seg.cover2 (Seg.closedH Q 0) (Seg.closedH R 0) axis
  have hc₁ := bottom_chord (a := -l.x) (b := j.x) hq hb
  have hc₂ := cross_chord (a := -l.x) (b := j.x) hr hk hl
  have hm : j.d-j.u ≤ i.e+l.u + 5/7*(k.u+l.u) := by
    unfold Leg.x at hc hc₁ hc₂
    linarith only [hc,hc₁,hc₂]
  linarith only [hm,j.cost,j.en,i.low,hu,ks,ls,r,t,k.low]

end SixCover.Cyc4
