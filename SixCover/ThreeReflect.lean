import SixCover.ThreeRoute
import SixCover.SideFrame

/-! Relabelling both possible upper-side gaps into the same left-side orientation. -/
noncomputable section
namespace SixCover.Three
variable {A B D E C F : Square}

private lemma flip_bot_left (h : A.Contains (-1) (-1)) : bot A.flipX = bot A := by
  obtain ⟨l,ls⟩ := botA h
  obtain ⟨r,rs⟩ := botB (B:=A.flipX) (by simpa using h)
  have ha : bot A ≤ 2 := by
    have e := (Seg.start (closedH A (-1)) (by norm_num : (-1:ℝ) ≤ 1) h).1
    unfold bot hor
    linarith only [e]
  have hb : bot A.flipX ≤ 2 := by
    have e := (Seg.finish (closedH A.flipX (-1)) (by norm_num : (-1:ℝ) ≤ 1)
      (by simpa using h)).1
    unfold bot hor
    linarith only [e]
  have s := ls (bot A.flipX-1) (by linarith only [bot₀ A.flipX]) (by linarith only [hb])
    (by simpa [neg_sub] using r)
  have t := rs (1-bot A) (by linarith only [ha]) (by linarith only [bot₀ A])
    (by simpa [neg_sub] using l)
  linarith only [s,t]

private lemma flip_bot_right (h : B.Contains 1 (-1)) : bot B.flipX = bot B := by
  have k := flip_bot_left (A:=B.flipX) (by simpa using h)
  simpa [bot,hor] using k.symm

private lemma flip_top_left (h : E.Contains (-1) 1) : top E.flipX = top E := by
  obtain ⟨l,ls⟩ := topE h
  obtain ⟨r,rs⟩ := topD (D:=E.flipX) (by simpa using h)
  have ha : top E ≤ 2 := by
    have e := (Seg.start (closedH E 1) (by norm_num : (-1:ℝ) ≤ 1) h).1
    unfold top hor
    linarith only [e]
  have hb : top E.flipX ≤ 2 := by
    have e := (Seg.finish (closedH E.flipX 1) (by norm_num : (-1:ℝ) ≤ 1)
      (by simpa using h)).1
    unfold top hor
    linarith only [e]
  have s := ls (top E.flipX-1) (by linarith only [top₀ E.flipX]) (by linarith only [hb])
    (by simpa [neg_sub] using r)
  have t := rs (1-top E) (by linarith only [ha]) (by linarith only [top₀ E])
    (by simpa [neg_sub] using l)
  linarith only [s,t]

private lemma flip_top_right (h : D.Contains 1 1) : top D.flipX = top D := by
  have k := flip_top_left (E:=D.flipX) (by simpa using h)
  simpa [top,hor] using k.symm

lemma reflected_side (p : Base A B D E C F) (hc : C.Contains 0 0)
    (hf : ¬ F.Contains 0 0) (ht : 2 ≤ top D + top E) (hm : B.Contains 1 0)
    (hg : rig B+rig D < 2) :
    Side.Setup B.flipX A.flipX E.flipX D.flipX C.flipX F.flipX := by
  have eq (Q : Square) : lef Q.flipX = rig Q := by
    have K : Q.flipX.Contains (-1) = Q.Contains 1 := funext (fun y => by simp)
    simp only [lef,rig,ver,K]
  refine ⟨(p.asFrame hc).flipX,by simpa using hm,.inl (by simpa using p.ma),?_,
    by simpa using p.bottom,?_,?_,?_,by simpa using hf,?_,?_⟩
  · rw [flip_bot_left p.bl]
    linarith only [p.legA.d0]
  · rw [flip_bot_right p.br]
    simpa [neg_sub] using p.endB
  · rw [flip_bot_left p.bl]
    simpa [neg_sub] using p.endA
  · rintro ⟨x,H⟩
    exact p.dry ⟨-x,by simpa using H⟩
  · rw [flip_top_left p.tl,flip_top_right p.tr]
    linarith only [ht]
  · rw [eq,eq]
    exact hg

lemma direct_side (p : Base A B D E C F) (hc : C.Contains 0 0)
    (hf : ¬ F.Contains 0 0) (ht : 2 ≤ top D + top E) (hg : lef A+lef E < 2) :
    Side.Setup A B D E C F :=
  ⟨p.asFrame hc,p.ma,p.mr,p.bot_lt,p.bottom,p.endA,p.endB,p.dry,hf,ht,hg⟩

end SixCover.Three
