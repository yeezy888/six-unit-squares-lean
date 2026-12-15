import SixCover.ThreeAxis

/-! Eliminate the top excess by comparing pairs of arguments with a fixed sum. -/
noncomputable section
namespace SixCover.Three.Top

variable {a b u v l r Δ T S₁ S₂ : ℝ}

private lemma qdiff (ha : a ≤ 1) (hb : b ≤ 1) :
    q b-q a = 2*(b-a)/((2-a)*(2-b)) := by
  have h : 0 < 2-a := by linarith
  have h' : 0 < 2-b := by linarith
  unfold q
  field_simp
  ring

/-- Moving outwards at fixed sum increases the sum of the two values of q. -/
lemma spread (ha : a ≤ u) (ha' : a ≤ v) (he : u+v=a+b) (hb : b ≤ 1) :
    q u+q v ≤ q a+q b := by
  rw [show q u+q v ≤ q a+q b ↔ q u-q a ≤ q b-q v by constructor <;> intro h <;> linarith only [h]]
  rw [qdiff (by linarith) (by linarith),qdiff (by linarith) hb,show b-v=u-a by linarith]
  have hu : 0 < 2-v := by linarith
  have hv : 0 < 2-b := by linarith
  exact div_le_div_of_nonneg_left (by linarith) (mul_pos hu hv)
    (mul_le_mul (by linarith) (by linarith) hv.le (by linarith))

private lemma qstep (h : 0 ≤ Δ) (h' : b+Δ ≤ 1) :
    q (b+Δ) ≤ q b+2*Δ := by
  have k : 1 ≤ (2-b)*(2-(b+Δ)) := by
    nlinarith only [mul_le_mul (show (1:ℝ) ≤ 2-b by linarith)
      (show 1 ≤ 2-(b+Δ) by linarith) (by norm_num) (by linarith)]
  rw [add_comm (q b), ← sub_le_iff_le_add,qdiff (by linarith) h',
      div_le_iff₀ (by linarith : 0 < (2-b)*(2-(b+Δ)))]
  linarith only [mul_le_mul_of_nonneg_left k h]

private lemma qsmall (h : 0 ≤ Δ) (h' : b+Δ ≤ 1/2) :
    q (b+Δ) ≤ q b+Δ := by
  have k : 2 ≤ (2-b)*(2-(b+Δ)) := by
    linarith only [mul_le_mul (show (3:ℝ)/2 ≤ 2-b by linarith)
      (show 3/2 ≤ 2-(b+Δ) by linarith) (by norm_num) (by linarith)]
  rw [add_comm (q b), ← sub_le_iff_le_add,qdiff (by linarith) (by linarith),
      div_le_iff₀ (by linarith : 0 < (2-b)*(2-(b+Δ)))]
  linarith only [mul_le_mul_of_nonneg_left k h]

private lemma tip (ha : 0 < a) (hb : 0 < b) (he : a+b+a*b=1)
    (h : 0 ≤ Δ) (h' : Δ < 1/6) (hk : 4*Δ < a) :
    q (Δ+q (b+Δ)) ≤ q b+2*Δ := by
  have hab : a+b < 1 := by linarith only [he,mul_pos ha hb]
  have hm : b+Δ ≤ 1 := by linarith
  by_cases hu : 1/3 ≤ b
  · have h₁ : Δ ≤ a*b := by linarith only [hk,mul_le_mul_of_nonneg_left hu ha.le,ha]
    have h₂ : q (b+Δ) ≤ b := by
      unfold q
      rw [div_le_iff₀ (by linarith : 0 < 2-(b+Δ))]
      linarith only [h₁,mul_le_mul_of_nonneg_left h₁ hb.le,congrArg (fun z : ℝ => z*b) he]
    exact (qmono (by linarith only [h₂]) hm).trans (qstep h hm)
  · have h₁ : 0 ≤ q (b+Δ) := div_nonneg (by linarith) (by linarith)
    have h₂ := qle (show 0 ≤ b+Δ by linarith) hm
    linarith only [qle (add_nonneg h h₁) (by linarith),qsmall h (show b+Δ ≤ 1/2 by linarith)]

private lemma second (ha : 0 < a) (hb : 0 < b) (he : a+b+a*b=1)
    (h : 0 ≤ Δ) (h' : Δ < 1/6) (hT : Δ < T)
    (hl : 3*Δ < l) (hl' : l+T < a) (hr : r < b+Δ) :
    q l-2*Δ+q (T+q r) ≤ max (q a+q b) (q (a+q b)) := by
  have hab : a+b < 1 := by linarith only [he,mul_pos ha hb]
  have hm : b+Δ ≤ 1 := by linarith
  have hq := qle (show 0 ≤ b+Δ by linarith) hm
  let v := a-l+q (b+Δ)
  have hv : v ≤ 1 := by unfold v; linarith
  have kv : q (T+q r) ≤ q v := qmono
    (by unfold v; linarith only [hl',qmono hr.le hm]) hv
  rcases le_total l v with hlu|hvu
  · apply le_trans _ (le_max_right _ _)
    have hj : a-3*Δ+q (b+Δ) ≤ 1 := by linarith
    have hs := spread hl.le (hl.le.trans hlu) (show l+v=3*Δ+(a-3*Δ+q (b+Δ))
      by unfold v; ring) hj
    have ht : q (3*Δ) ≤ 2*Δ := by
      unfold q
      rw [div_le_iff₀ (by linarith : 0 < 2-3*Δ)]
      linarith only [mul_le_mul_of_nonneg_left h'.le h]
    have hw := qmono (show a-3*Δ+q (b+Δ) ≤ a+q b by linarith only [qstep h hm,h])
      (by linarith only [hab,qle hb.le (by linarith : b ≤ 1)])
    linarith only [kv,hs,ht,hw]
  · apply le_trans _ (le_max_left _ _)
    have ht : Δ+q (b+Δ) ≤ v := by unfold v; linarith
    have hs := spread (ht.trans hvu) ht (show l+v=Δ+q (b+Δ)+(a-Δ) by unfold v; ring)
      (by linarith)
    have hu := tip ha hb he h h' (by linarith)
    linarith only [kv,hs,hu,qmono (show a-Δ ≤ a by linarith) (by linarith)]

lemma sum (ha : 0 < a) (hb : 0 < b) (he : a+b+a*b=1)
    (h : 0 ≤ Δ) (h' : Δ < 1/6) (hT : Δ < T)
    (hl : 3*Δ < l) (hl' : l+T < a) (hr : r < b+Δ)
    (h₁ : S₁ < q l-2*Δ) (h₂ : S₂ < max (q T+q r) (q (T+q r))) :
    S₁+S₂ < max (q a+q b) (q (a+q b)) := by
  rcases lt_max_iff.mp h₂ with h₂|h₂
  · apply lt_of_lt_of_le _ (le_max_left _ _)
    have hab : a+b < 1 := by linarith only [he,mul_pos ha hb]
    have hm : b+Δ ≤ 1 := by linarith
    have hs := spread (show 0 ≤ l by linarith) (show 0 ≤ T by linarith)
      (show l+T=0+(l+T) by ring) (by linarith)
    rw [show q 0=0 by norm_num [q]] at hs
    linarith only [hs,h₁,h₂,qmono hl'.le (by linarith),qmono hr.le hm,qstep h hm]
  · exact (add_lt_add h₁ h₂).trans_le (second ha hb he h h' hT hl hl' hr)

end SixCover.Three.Top
