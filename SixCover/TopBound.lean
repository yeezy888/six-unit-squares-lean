import SixCover.ThreeAxis

/-! Exact rational majorants for the two orders of the half-angle parameters. -/
noncomputable section
namespace SixCover.Three.Top
variable {t c a b d r Δ : ℝ}

def value (a b : ℝ) := max (q a+q b) (q (a+q b))

private lemma rational (ht : 0 < t) (ht' : t ≤ 5/12)
    (h₁ : 2*(2*t^2-t+1) ≤ c*(2-t)*(3*t+1))
    (h₂ : t^2-t+1 ≤ c*(1+2*t-2*t^2))
    (h₃ : 3*t^2+1 ≤ c*(1+6*t-3*t^2)) :
    value t (g t) ≤ c ∧ value (g t) t ≤ c := by
  have hn : 0 < 1+t := by positivity
  have hu : 0 < 2-t := by linarith
  have hv : 0 < 3*t+1 := by positivity
  have hg : 0 ≤ g t := div_nonneg (by linarith) hn.le
  have hg' : g t ≤ 1-t := by
    unfold g
    rw [div_le_iff₀ hn]
    nlinarith
  have hq : q (g t) = (1-t)/(3*t+1) := by
    unfold q g
    rw [show 2-(1-t)/(1+t) = (3*t+1)/(1+t) by field_simp; ring]
    field_simp
  have h₁' : q t+q (g t) ≤ c := by
    rw [hq]
    unfold q
    field_simp
    linarith only [h₁]
  have h₂' : q (g t+q t) ≤ c := by
    have hd : 0 < 2-(g t+q t) := by linarith only [qle ht.le (by linarith : t ≤ 1),hg']
    unfold q at hd ⊢
    rw [div_le_iff₀ hd]
    unfold g
    field_simp
    linarith only [h₂]
  have h₃' : q (t+q (g t)) ≤ c := by
    have hd : 0 < 2-(t+q (g t)) :=
      by linarith only [qle hg (by linarith : g t ≤ 1),hg']
    rw [hq] at hd ⊢
    unfold q
    rw [div_le_iff₀ hd]
    field_simp
    linarith only [h₃]
  exact ⟨max_le h₁' h₃',max_le (by linarith only [h₁']) h₂'⟩

private lemma high (ht : 4/15 ≤ t) (ht' : t ≤ 5/12) :
    value t (g t) ≤ 7/12 ∧ value (g t) t ≤ 7/12 := by
  have hs := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr ht')
  apply rational (by linarith) ht'
  all_goals linarith only [hs,ht,ht']

private lemma small (ht : 0 < t) (ht' : t < 4/15) :
    value t (g t) ≤ 1-3/2*t ∧ value (g t) t ≤ 1-3/2*t := by
  have hs : 0 ≤ 9*t^2-29*t+8 := by nlinarith
  have hu : 0 ≤ 2*t^2-4*t+1 := by nlinarith [sq_nonneg (t-4/15)]
  have hv : 0 ≤ 3*t^2-10*t+3 := by nlinarith
  apply rational ht (by linarith)
  · linarith only [mul_nonneg ht.le hs]
  · linarith only [mul_nonneg ht.le hu]
  · linarith only [mul_nonneg ht.le hv]

private lemma relation (ha : 0 < a) (he : a+b+a*b=1) : b = g a := by
  unfold g
  rw [eq_div_iff (by positivity : 1+a ≠ 0)]
  linarith only [he]

lemma majorants (ha : 0 < a) (hb : 0 < b) (he : a+b+a*b=1) :
    (4/15 ≤ min a b → value a b ≤ 7/12) ∧
    (min a b < 4/15 → value a b ≤ 1-3/2*min a b) := by
  have hu : min a b ≤ 5/12 := by
    by_contra! h
    obtain ⟨u,v⟩ := lt_min_iff.mp h
    linarith only [u,v,he,mul_lt_mul_of_pos_left v ha,
      mul_lt_mul_of_pos_left u (show (0:ℝ) < 5/12 by norm_num)]
  rcases le_total a b with h|h
  · rw [min_eq_left h] at hu ⊢
    rw [relation ha he]
    exact ⟨fun k => (high k hu).1,fun k => (small ha k).1⟩
  · rw [min_eq_right h] at hu ⊢
    rw [relation hb (show b+a+b*a=1 by linarith only [he])]
    exact ⟨fun k => (high k hu).2,fun k => (small hb k).2⟩

lemma short (ha : 0 < a) (he : a+b+a*b=1) (hΔ : Δ < 1/6)
    (hk : 4*Δ < a) (hr : r < b+Δ) (ht : min a b < 4/15)
    (hd : d < min a b) : r+d < 1 := by
  rcases le_total a b with h|h
  · rw [min_eq_left h] at ht hd
    have hv : 1/2 < b := by
      by_contra! h'
      linarith only [he,h',ht,mul_le_mul_of_nonneg_left h' ha.le]
    linarith only [mul_lt_mul_of_pos_left hv ha,hd,he,hk,hr,ha]
  · rw [min_eq_right h] at ht hd
    linarith only [ht,hd,hr,hΔ]

end SixCover.Three.Top
