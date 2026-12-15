import SixCover.Blend

noncomputable section
namespace SixCover.Interp
set_option maxHeartbeats 1500000

def z0 : ℝ := 811/5660
def cost (y : ℝ) := min (J y) (0.415:ℝ)

theorem vert {x A w y : ℝ} (hx : x < 1) (hA : 0 ≤ A) (hw : 0 ≤ w)
    (hy : 1/32 ≤ y) (hy' : y ≤ 0.19)
    (g0 : Good x (1/32) A w (J (1/32))) (g1 : Good x z0 A w 0.415)
    (g2 : Good x 0.19 A w 0.415) : Good x y A w (cost y) := by
  have hz : J z0 = 0.415 := by norm_num [J,z0]
  have l0 : x+0.147-w*(1/32) < 2 := by linarith
  have l1 : x+0.147-w*z0 < 2 := by unfold z0; linarith
  have l2 : x+0.147-w*0.19 < 2 := by linarith
  rcases le_total y z0 with h | h
  · obtain ⟨t,ht,ht',rfl⟩ := param (show (1:ℝ)/32 < z0 by norm_num [z0]) hy h
    rw [← hz] at g1
    have u := byY ht ht' hA (by norm_num) (by norm_num [z0]) (by norm_num)
      (by norm_num [z0]) l0 l1 g0 g1
    have v : cost (mix t (1/32) z0) ≤ mix t (J (1/32)) (J z0) :=
      (min_le_left _ _).trans (J_mix ht ht' (by norm_num) (by norm_num [z0]))
    unfold Good at *
    linarith only [u,v]
  · obtain ⟨t,ht,ht',rfl⟩ := param (show z0 < 0.19 by norm_num [z0]) h hy'
    have u := byY ht ht' hA (by norm_num [z0]) (by norm_num)
      (by norm_num [z0]) (by norm_num) l1 l2 g1 g2
    rw [show mix t 0.415 0.415 = 0.415 by unfold mix; ring] at u
    unfold Good at *
    linarith only [u,show cost (mix t z0 0.19) ≤ 0.415 from min_le_right _ _]

variable {y : ℝ} (hy : 1/32 ≤ y) (hy' : y ≤ 0.19)
include hy hy'

theorem edge0 : Good 0.3 y 0.64 0.96 (cost y) := by
  apply vert (by norm_num) (by norm_num) (by norm_num) hy hy'
  all_goals norm_num [Good,N,K,q,J,z0]

theorem edge1 : Good 0.41 y 0.97 0.52 (cost y) := by
  apply vert (by norm_num) (by norm_num) (by norm_num) hy hy'
  all_goals norm_num [Good,N,K,q,J,z0]

theorem edge2 : Good 0.41 y 0.97 0 (cost y) := by
  apply vert (by norm_num) (by norm_num) (by norm_num) hy hy'
  all_goals norm_num [Good,N,K,q,J,z0]

theorem edge3 : Good 0.6 y 1.54 0 (cost y) := by
  apply vert (by norm_num) (by norm_num) (by norm_num) hy hy'
  all_goals norm_num [Good,N,K,q,J,z0]

theorem edge4 : Good 0.6 y 1.8 0 (cost y) := by
  apply vert (by norm_num) (by norm_num) (by norm_num) hy hy'
  all_goals norm_num [Good,N,K,q,J,z0]

theorem edge5 : Good (5/7) y 2.6 0 (cost y) := by
  apply vert (by norm_num) (by norm_num) (by norm_num) hy hy'
  all_goals norm_num [Good,N,K,q,J,z0]

theorem rect1 {x : ℝ} (ha : 0.3 ≤ x) (hb : x ≤ 0.41) :
    Good x y (3*x-0.26) (2.16-4*x) (cost y) := by
  obtain ⟨t,ht,ht',rfl⟩ := param (by norm_num : (0.3:ℝ) < 0.41) ha hb
  have u := byX ht ht' (by norm_num) (by norm_num) (by linarith) (by linarith)
    (edge0 hy hy') (edge1 hy hy')
  convert u using 1 <;> unfold mix <;> ring

theorem rect2 {x : ℝ} (ha : 0.41 ≤ x) (hb : x ≤ 0.6) :
    Good x y (3*x-0.26) 0 (cost y) := by
  obtain ⟨t,ht,ht',rfl⟩ := param (by norm_num : (0.41:ℝ) < 0.6) ha hb
  have u := byX ht ht' (by norm_num) (by norm_num) (by linarith) (by linarith)
    (edge2 hy hy') (edge3 hy hy')
  convert u using 1 <;> unfold mix <;> ring

theorem rect3 {x : ℝ} (ha : 0.6 ≤ x) (hb : x ≤ 5/7) :
    Good x y (7*x-2.4) 0 (cost y) := by
  obtain ⟨t,ht,ht',rfl⟩ := param (by norm_num : (0.6:ℝ) < 5/7) ha hb
  have u := byX ht ht' (by norm_num) (by norm_num) (by linarith) (by linarith)
    (edge4 hy hy') (edge5 hy hy')
  convert u using 1 <;> unfold mix <;> ring
end SixCover.Interp
