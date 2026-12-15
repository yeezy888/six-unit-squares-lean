import SixCover.Basic

/-! Separate concavity on the rectangles used in the small inclination case.
    Every interpolation, including the rational endpoint checks, is exact. -/
noncomputable section
namespace SixCover.Interp
set_option maxHeartbeats 1000000

def mix (t a b : ℝ) := (1-t)*a+t*b

variable {t a b : ℝ}

theorem param (hab : a < b) {z : ℝ} (ha : a ≤ z) (hb : z ≤ b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = mix t a b := by
  have hp : 0 < b-a := by linarith
  refine ⟨(z-a)/(b-a),div_nonneg (by linarith) hp.le, (div_le_iff₀ hp).2 (by linarith), ?_⟩
  unfold mix
  field_simp
  ring

variable (h0 : 0 ≤ t) (h1 : t ≤ 1)
include h0 h1

theorem mix_pos (ha : 0 < a) (hb : 0 < b) : 0 < mix t a b := by
  unfold mix
  rcases h0.eq_or_lt with rfl | ht
  · simpa using ha
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) ha.le) (mul_pos ht hb)

theorem mix_lt {c d : ℝ} (ha : a < c) (hb : b < d) : mix t a b < mix t c d := by
  have h := mix_pos h0 h1 (sub_pos.mpr ha) (sub_pos.mpr hb)
  unfold mix at *
  linarith only [h]

theorem inv_mix (ha : 0 < a) (hb : 0 < b) :
    1 / mix t a b ≤ mix t (1/a) (1/b) := by
  rw [div_le_iff₀ (mix_pos h0 h1 ha hb)]
  unfold mix
  field_simp
  linarith only [mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (sq_nonneg (a-b))]

theorem affine_inv {u v r : ℝ} (ha : 0 < u+v*a) (hb : 0 < u+v*b) (hr : 0 ≤ r) :
    r/(u+v*mix t a b) ≤ mix t (r/(u+v*a)) (r/(u+v*b)) := by
  rw [show u+v*mix t a b = mix t (u+v*a) (u+v*b) by unfold mix; ring]
  have h := mul_le_mul_of_nonneg_left (inv_mix h0 h1 ha hb) hr
  simp only [div_eq_mul_inv,one_mul] at *
  unfold mix at *
  linarith only [h]

theorem N_mix (ha : 0 < a) (hb : 0 < b) : mix t (N a) (N b) ≤ N (mix t a b) := by
  have H (z : ℝ) (hz : 0 < z) : N z = 2 - 2/(1+1*z) := by
    unfold N
    rw [one_mul]
    field_simp
    ring
  rw [H a ha,H b hb,H _ (mix_pos h0 h1 ha hb)]
  have u := affine_inv (u:=1) (v:=1) (a:=a) (b:=b) (r:=2) h0 h1
    (by positivity) (by positivity) (by norm_num)
  unfold mix at *
  linarith only [u]

theorem q_mix (ha : a < 2) (hb : b < 2) : q (mix t a b) ≤ mix t (q a) (q b) := by
  have H (z : ℝ) (hz : z < 2) : q z = 2/(2+(-1)*z) - 1 := by
    unfold q
    rw [show 2+(-1)*z=2-z by ring]
    have hz' : 0 < 2-z := by linarith
    field_simp
    ring
  have h2 := mix_lt h0 h1 ha hb
  rw [show mix t 2 2 = 2 by unfold mix; ring] at h2
  rw [H a ha,H b hb,H _ h2]
  have u := affine_inv (u:=2) (v:=-1) (a:=a) (b:=b) (r:=2) h0 h1
    (by linarith) (by linarith) (by norm_num)
  unfold mix at *
  linarith only [u]

theorem K_mix (ha : 0 < 1-2*a^2) (hb : 0 < 1-2*b^2) :
    K (mix t a b) ≤ mix t (K a) (K b) := by
  have H (z : ℝ) (hz : 0 < 1-2*z^2) : K z = (1/(1-2*z^2)-1)/2 := by
    unfold K
    rw [div_eq_iff (ne_of_gt hz)]
    have id := div_mul_cancel₀ (1:ℝ) (ne_of_gt hz)
    linarith only [id]
  have u := inv_mix h0 h1 ha hb
  have h2 : mix t (1-2*a^2) (1-2*b^2) ≤ 1-2*(mix t a b)^2 := by
    unfold mix
    linarith only [mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (sq_nonneg (a-b))]
  have v := mix_pos h0 h1 ha hb
  have w := (one_div_le_one_div_of_le v h2).trans u
  rw [H a ha,H b hb,H _ (v.trans_le h2)]
  unfold mix at *
  linarith only [w]


def J (z : ℝ) := (0.15+z)/(0.85-z)

theorem J_mix (ha : a < 0.85) (hb : b < 0.85) : J (mix t a b) ≤ mix t (J a) (J b) := by
  have H (z : ℝ) (hz : z < 0.85) : J z = 1/(0.85+(-1)*z) - 1 := by
    unfold J
    rw [show 0.85+(-1)*z=0.85-z by ring]
    have hz' : 0 < 0.85-z := by linarith
    field_simp
    ring
  have h2 := mix_lt h0 h1 ha hb
  rw [show mix t 0.85 0.85 = 0.85 by unfold mix; ring] at h2
  rw [H a ha,H b hb,H _ h2]
  have u := affine_inv (u:=0.85) (v:=-1) (a:=a) (b:=b) (r:=1) h0 h1
    (by linarith) (by linarith) (by norm_num)
  unfold mix at *
  linarith only [u]

def Good (x y A w d : ℝ) : Prop :=
  q (x+0.147-w*y) + K y + d < N x + A*N y

theorem byY {x A w d f : ℝ} (hA : 0 ≤ A)
    (ha : 0 < a) (hb : 0 < b) (ka : 0 < 1-2*a^2) (kb : 0 < 1-2*b^2)
    (la : x+0.147-w*a < 2) (lb : x+0.147-w*b < 2)
    (ga : Good x a A w d) (gb : Good x b A w f) :
    Good x (mix t a b) A w (mix t d f) := by
  unfold Good at *
  have u := mix_lt h0 h1 ga gb
  have v := mul_le_mul_of_nonneg_left (N_mix h0 h1 ha hb) hA
  have j := K_mix h0 h1 ka kb
  have k := q_mix h0 h1 la lb
  rw [show mix t (x+0.147-w*a) (x+0.147-w*b) = x+0.147-w*mix t a b by unfold mix; ring] at k
  unfold mix at *
  linarith only [u,v,j,k]

theorem byX {y A B w v d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (la : a+0.147-w*y < 2) (lb : b+0.147-v*y < 2)
    (ga : Good a y A w d) (gb : Good b y B v d) :
    Good (mix t a b) y (mix t A B) (mix t w v) d := by
  unfold Good at *
  have u := mix_lt h0 h1 ga gb
  have n := N_mix h0 h1 ha hb
  have k := q_mix h0 h1 la lb
  rw [show mix t (a+0.147-w*y) (b+0.147-v*y) = mix t a b+0.147-mix t w v*y by unfold mix; ring] at k
  unfold mix at *
  linarith only [u,n,k]

end SixCover.Interp
