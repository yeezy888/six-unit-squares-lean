import SixCover.Main
import SixCover.Axial
import SixCover.AdjCover
import SixCover.Symm

/-!
The six segments for the adjacent-midpoint obstruction: the sides of the
top right unit cell together with the upper half of the left side and the
right half of the bottom side of the target.  Their total length is six.
-/

noncomputable section
namespace SixCover.Adj
open Seg

def hor (Q : Square) (y : ℝ) : ℝ := len (fun x => Q.Contains x y) 0 1
def ver (Q : Square) (x : ℝ) : ℝ := len (fun y => Q.Contains x y) 0 1
def total (Q : Square) : ℝ :=
  hor Q (-1) + hor Q 0 + hor Q 1 + ver Q (-1) + ver Q 0 + ver Q 1

variable {Q : Square} {z x y : ℝ}

@[simp] theorem swap_hor (Q : Square) (z : ℝ) : hor Q.swap z = ver Q z := by
  simp only [hor, ver, Square.swap_mem]

@[simp] theorem swap_ver (Q : Square) (z : ℝ) : ver Q.swap z = hor Q z := by
  simp only [hor, ver, Square.swap_mem]

@[simp] theorem swap_total (Q : Square) : total Q.swap = total Q := by
  simp only [total, swap_hor, swap_ver]
  ring

theorem hor_nn (Q : Square) (z : ℝ) : 0 ≤ hor Q z := nonneg _ _ _
theorem ver_nn (Q : Square) (z : ℝ) : 0 ≤ ver Q z := nonneg _ _ _

theorem hor_zero (h : ∀ x, 0 ≤ x → x ≤ 1 → ¬ Q.Contains x z) : hor Q z = 0 :=
  empty h

theorem ver_zero (h : ∀ y, 0 ≤ y → y ≤ 1 → ¬ Q.Contains z y) : ver Q z = 0 :=
  empty h

theorem start_h (h : Q.Contains 0 z) : Q.Contains (hor Q z) z := by
  simpa only [zero_add, hor] using
    (start (closedH Q z) (by norm_num : (0:ℝ) ≤ 1) h).2.1

theorem start_v (h : Q.Contains z 0) : Q.Contains z (ver Q z) := by
  simpa only [zero_add, ver] using
    (start (closedV Q z) (by norm_num : (0:ℝ) ≤ 1) h).2.1

theorem finish_h (h : Q.Contains 1 z) : Q.Contains (1-hor Q z) z :=
  (finish (closedH Q z) (by norm_num : (0:ℝ) ≤ 1) h).2.1

theorem h_endpoints (hp : 0 < hor Q z) :
    ∃ l r : ℝ, 0 ≤ l ∧ l ≤ r ∧ r ≤ 1 ∧ Q.Contains l z ∧ Q.Contains r z ∧ hor Q z = r-l := by
  have hn : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ Q.Contains t z := by
    by_contra! h
    exact hp.ne' (hor_zero h)
  obtain ⟨l,r,hl,h,hr,ql,qr,he,_⟩ := ends (closedH Q z) hn
  exact ⟨l,r,hl,h,hr,ql,qr,he⟩

theorem hor_le (Q : Square) (z : ℝ) : hor Q z ≤ 1 := by
  rcases lt_or_ge 0 (hor Q z) with hp | hp
  · obtain ⟨_,_,hl,_,hr,_,_,he⟩ := h_endpoints hp
    linarith
  · linarith

theorem h_pair (hw : Q.w < 1) (he : z+1 = y) : hor Q z + hor Q y ≤ 1 := by
  rcases lt_or_ge 0 (hor Q z) with p | p
  · rcases lt_or_ge 0 (hor Q y) with q | q
    · subst y
      obtain ⟨_,_,_,_,_,ha,hb,h₁⟩ := h_endpoints p
      obtain ⟨_,_,_,_,_,hc,hd,h₂⟩ := h_endpoints q
      linarith only [h₁,h₂,Chords.horizontal hw ha hb hc hd]
    · linarith only [hor_le Q z,q]
  · linarith only [hor_le Q y,p]

theorem v_pair (hw : Q.w < 1) (he : z+1 = y) : ver Q z + ver Q y ≤ 1 := by
  simpa only [swap_hor] using h_pair (Q := Q.swap) hw he

theorem between_h {l r : ℝ} (hl : Q.Contains l y) (hr : Q.Contains r y)
    (h₁ : l ≤ x) (h₂ : x ≤ r) : Q.Contains x y := by
  unfold Square.Contains Inside at *
  exact ⟨by linarith only [hl.1,mul_le_mul_of_nonneg_left h₁ Q.hc],
    by linarith only [hr.2.1,mul_le_mul_of_nonneg_left h₂ Q.hc],
    by linarith only [hr.2.2.1,mul_le_mul_of_nonneg_left h₂ Q.hs],
    by linarith only [hl.2.2.2,mul_le_mul_of_nonneg_left h₁ Q.hs]⟩

theorem absent_h (hl : Q.Contains (-1) y) (hm : ¬ Q.Contains 0 y) : hor Q y = 0 := by
  apply hor_zero
  intro x hx _ h
  exact hm (between_h hl h (by norm_num) hx)

theorem absent_v (hl : Q.Contains x (-1)) (hm : ¬ Q.Contains x 0) : ver Q x = 0 := by
  rw [← swap_hor]
  exact absent_h (by simpa using hl) (by simpa using hm)

theorem far_h {u v : ℝ} (hw : Q.w < 1) (h : Q.Contains u v)
    (hr : (v-z)^2 ≥ 2) : hor Q z = 0 := by
  apply hor_zero
  intro t _ _ ht
  linarith only [distance hw h ht, sq_nonneg (u-t), hr]

theorem far_v {u v : ℝ} (hw : Q.w < 1) (h : Q.Contains u v)
    (hr : (u-z)^2 ≥ 2) : ver Q z = 0 := by
  apply ver_zero
  intro t _ _ ht
  linarith only [distance hw h ht, sq_nonneg (v-t), hr]

theorem away_h {v : ℝ} (hw : Q.w < 1) (h : Q.Contains (-1) v)
    (hr : (v-z)^2 ≥ 1) : hor Q z = 0 := by
  apply hor_zero
  intro t ht _ hq
  linarith only [distance hw h hq, sq_nonneg t, ht, hr]

theorem away_v {u : ℝ} (hw : Q.w < 1) (h : Q.Contains u (-1))
    (hr : (u-z)^2 ≥ 1) : ver Q z = 0 := by
  apply ver_zero
  intro t ht _ hq
  linarith only [distance hw h hq, sq_nonneg t, ht, hr]

theorem total_cover {A B D E C F : Square} (p : Frame A B D E C F) :
    6 ≤ total A + total B + total D + total E + total C + total F := by
  have hlo (z : ℝ) (l : -1 ≤ z) (u : z ≤ 1) :
      1 ≤ hor A z + hor B z + hor D z + hor E z + hor C z + hor F z := by
    have h := cover6 (a := 0) (b := 1) (closedH A z) (closedH B z) (closedH D z)
      (closedH E z) (closedH C z) (closedH F z)
      (fun x h₁ h₂ => p.cover x z (by linarith) h₂ l u)
    simpa only [hor,sub_zero] using h
  have vlo (z : ℝ) (l : -1 ≤ z) (u : z ≤ 1) :
      1 ≤ ver A z + ver B z + ver D z + ver E z + ver C z + ver F z := by
    have h := cover6 (a := 0) (b := 1) (closedV A z) (closedV B z) (closedV D z)
      (closedV E z) (closedV C z) (closedV F z)
      (fun y h₁ h₂ => p.cover z y l u (by linarith) h₂)
    simpa only [ver,sub_zero] using h
  unfold total
  linarith only [hlo (-1) le_rfl (by norm_num), hlo 0 (by norm_num) (by norm_num),
    hlo 1 (by norm_num) le_rfl, vlo (-1) le_rfl (by norm_num),
    vlo 0 (by norm_num) (by norm_num), vlo 1 (by norm_num) le_rfl]

end SixCover.Adj
