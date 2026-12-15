import SixCover.OppCurve

noncomputable section
namespace SixCover.Opp
open Three
variable {A B D E C F Q : Square} {a b u v r : ℝ}

lemma pair {x y : ℝ} (hw : Q.w < 1) (h₁ : Q.Contains x 0) (h₂ : Q.Contains x y)
    (h₃ : Q.Contains (x+1) 0) : y < 1 := by
  linarith only [Chords.vertical hw h₁ h₂ h₃ h₃]

lemma gap_len (h : E.Contains (-1) 1) (hp : ¬ E.Contains (-1) 0) : lef E < 1 := by
  by_contra! ht
  exact hp (midV (leftE h).1 h (by linarith) (by norm_num))

lemma left_len (hw : Q.w < 1) (h : Q.Contains (-1) a)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hn : ¬ Q.Contains (-1) 0) :
    lef Q + vert Q < 1 := by
  obtain ⟨l,r,hl,_,hr,hl',hr',he,_⟩ := Seg.ends (closedV Q (-1))
    ⟨a,show -1 ≤ a by linarith,ha',h⟩
  change Seg.len (Q.Contains (-1)) (-1) 1 + Seg.len (Q.Contains 0) (-1) 1 < 1
  rw [he]
  by_cases hc : ∃ z, -1 ≤ z ∧ z ≤ 1 ∧ Q.Contains 0 z
  · obtain ⟨x,y,_,_,_,hx,hy,eq,_⟩ := Seg.ends (closedV Q 0) hc
    rw [eq]
    exact Chords.vertical hw hl' hr' (by simpa using hx) (by simpa using hy)
  · push Not at hc
    rw [Seg.empty hc]
    have hpos : 0 < l := lt_of_not_ge (fun t => hn (midV hl' h t ha))
    linarith

lemma double_len (hw : Q.w < 1) (h : Q.Contains (-1) a)
    (ha : -1 ≤ a) (ha' : a ≤ 1) (hc : ∃ z, -1 ≤ z ∧ z ≤ 1 ∧ Q.Contains 0 z) :
    lef Q+vert Q < 1 := by
  obtain ⟨l,r,_,_,_,hl',hr',he,_⟩ := Seg.ends (closedV Q (-1)) ⟨a,ha,ha',h⟩
  obtain ⟨x,y,_,_,_,hx,hy,eq,_⟩ := Seg.ends (closedV Q 0) hc
  unfold lef vert ver
  rw [he,eq]
  exact Chords.vertical hw hl' hr' (by simpa using hx) (by simpa using hy)

lemma no_right_len {y : ℝ} (hw : Q.w < 1) (h : Q.Contains (-1) y) : rig Q = 0 :=
  Seg.empty (fun _ _ _ => no_right hw h)

lemma top_count (hw : Q.w < 1) (h : Q.Contains (-1) 1)
    (hn : ¬ Q.Contains (-1) 0) : lef Q+vert Q+rig Q < 1 := by
  rw [no_right_len hw h,add_zero]
  exact left_len hw h (by norm_num) le_rfl hn

lemma bottom_count (hw : Q.w < 1) (h : Q.Contains (-1) (-1))
    (hn : ¬ Q.Contains (-1) 0) : lef Q+vert Q+rig Q < 1 := by
  rw [no_right_len hw h,add_zero]
  by_cases hc : ∃ z, -1 ≤ z ∧ z ≤ 1 ∧ Q.Contains 0 z
  · exact double_len hw h le_rfl (by norm_num) hc
  · push Not at hc
    have t : lef Q < 1 := by
      by_contra! ht
      exact hn (midV h (leftA h).1 (by norm_num) (by linarith))
    unfold vert ver
    rw [Seg.empty hc,add_zero]
    exact t

lemma count_flip (Q : Square) :
    lef Q.flipX+vert Q.flipX+rig Q.flipX = lef Q+vert Q+rig Q := by
  have eq (x : ℝ) : ver Q.flipX x = ver Q (-x) := by
    have e : Q.flipX.Contains x = Q.Contains (-x) := by ext; simp
    unfold ver
    rw [e]
  unfold lef vert rig
  rw [eq,eq,eq,neg_neg,neg_zero]
  ring

lemma floating (p : Frame A B D E C F)
    (hC : C.Contains (-1) 0) (hF : F.Contains 1 0)
    (hL : Free A B D E (-1) 0) (hR : Free A B D E 1 0) :
    ∀ x, 0 ≤ x → x ≤ 1 → ¬ F.Contains 0 x := by
  intro x hx hx' hf
  have length (s : ℝ) (l : -1 ≤ s) (t : s ≤ 1) :
      2 ≤ ver A s+ver B s+ver D s+ver E s+ver C s+ver F s := by
    have z := Seg.cover6 (a:=-1) (b:=1) (closedV A s) (closedV B s) (closedV D s)
      (closedV E s) (closedV C s) (closedV F s) (fun y => p.cover s y l t)
    rw [show (1:ℝ)- -1 = 2 by norm_num] at z
    exact z
  have hA := bottom_count p.a p.bl hL.1
  have hE := top_count p.e p.tl hL.2.2.2
  have hB := bottom_count (Q:=B.flipX) p.b (by simpa using p.br) (by simpa using hR.2.1)
  have hD := top_count (Q:=D.flipX) p.d (by simpa using p.tr) (by simpa using hR.2.2.1)
  rw [count_flip] at hB hD
  have hc : lef C+vert C+rig C < 1 := by
    rw [no_right_len p.c hC,add_zero]
    exact double_len p.c hC (by norm_num) (by norm_num)
      ⟨0,by norm_num,by norm_num,p.center⟩
  have hff : lef F.flipX+vert F.flipX+rig F.flipX < 1 := by
    have h : F.flipX.Contains (-1) 0 := by simpa using hF
    rw [no_right_len (Q:=F.flipX) p.f h,add_zero]
    exact double_len (Q:=F.flipX) p.f h (by norm_num) (by norm_num)
      ⟨x,by linarith,hx',by simpa using hf⟩
  rw [count_flip] at hff
  unfold lef vert rig at *
  linarith only [length (-1) le_rfl (by norm_num),length 0 (by norm_num) (by norm_num),
    length 1 (by norm_num) le_rfl,hA,hB,hD,hE,hc,hff]

