import SixCover.Scaling

/-! Section 5. Projection estimates with supplied local endpoints. -/
namespace SixCover.Right

theorem local_bound {C : Square} {r D U : ℝ} (hw : C.w < 1)
    (hr : r ≤ 1) (ho : C.Contains 0 0) (hd : C.Contains 0 D)
    (hu : C.Contains 1 U) (hp : C.Contains 1 (1-r)) :
    D < U+q r := by
  have h₁ : C.c+C.s*(1-r) < 1 := by linarith only [(Projection.widths hw hp ho).1]
  have h₂ : C.s+C.c*(D-U) < 1 := by linarith only [(Projection.widths hw hd hu).2]
  have hc : 0 < C.c := by
    by_contra! h
    have z := le_antisymm h C.hc
    rw [z] at h₂
    nlinarith only [h₂,C.hs,C.hcs,z]
  have hs : 0 < C.s := by
    by_contra! h
    have z := le_antisymm h C.hs
    rw [z] at h₁
    nlinarith only [h₁,C.hc,C.hcs,z]
  have h₃ : (1-r)*(1+C.c) < C.s := by
    apply (mul_lt_mul_iff_left₀ hs).mp
    linarith only [C.hcs,mul_lt_mul_of_pos_right h₁ (by linarith : 0 < 1+C.c)]
  have h₄ : (D-U)*(1+C.c+C.s) < 1+C.c-C.s := by
    apply (mul_lt_mul_iff_left₀ hc).mp
    linarith only [C.hcs,mul_lt_mul_of_pos_right h₂ (by linarith : 0 < 1+C.c+C.s)]
  have h₅ : D-U < q r := by
    unfold q
    have hr' : 0 < 2-r := by linarith
    rw [lt_div_iff₀ hr']
    apply (mul_lt_mul_iff_left₀ (by linarith : 0 < 1+C.c+C.s)).mp
    linarith only [h₃,mul_lt_mul_of_pos_right h₄ hr']
  linarith only [h₅]

private theorem q_mono {u v : ℝ} (h : u ≤ v) (hv : v ≤ 1) : q u ≤ q v := by
  unfold q
  rw [div_le_div_iff₀ (by linarith : 0 < 2-u) (by linarith : 0 < 2-v)]
  linarith

/-- The two possibilities for the side midpoint. The implications supply
the endpoints extracted by closing a gap on the horizontal axis. -/
def Endpoints (T r S : ℝ) : Prop :=
  (∃ u, u < q T ∧ (u < 1-r → ∃ Q : Square, Q.w < 1 ∧ Q.Contains 0 0 ∧
    Q.Contains 0 S ∧ Q.Contains 1 u ∧ Q.Contains 1 (1-r))) ∨
  (∃ u, 0 ≤ u ∧ S < q (1-u) ∧ (u < 1-r → ∃ Q : Square, Q.w < 1 ∧ Q.Contains 0 0 ∧
    Q.Contains 0 (1-T) ∧ Q.Contains 1 u ∧ Q.Contains 1 (1-r)))

theorem bound {T r S : ℝ} (ht : 0 ≤ T) (hr : 0 < r) (hr' : r ≤ 1)
    (ht' : T < 1-r) (ep : Endpoints T r S) : S < max (q T+q r) (q (T+q r)) := by
  have qt : q T ≤ T := by
    unfold q
    rw [div_le_iff₀ (by linarith : 0 < 2-T)]
    nlinarith
  rcases ep with ⟨u,hu,he⟩|⟨u,hu,hs,he⟩
  · obtain ⟨C,hw,ho,hd,hu',hp⟩ := he (by linarith)
    apply lt_of_lt_of_le _ (le_max_left _ _)
    linarith only [hu,local_bound hw hr' ho hd hu' hp]
  · rcases lt_or_ge u (1-r) with h|h
    · obtain ⟨C,hw,ho,hd,hu',hp⟩ := he h
      have h' := local_bound hw hr' ho hd hu' hp
      have qr : q r ≤ r := by
        unfold q
        rw [div_le_iff₀ (by linarith : 0 < 2-r)]
        nlinarith
      exact lt_of_lt_of_le (lt_of_lt_of_le hs (q_mono (v:=T+q r) (by linarith) (by linarith)))
        (le_max_right _ _)
    · have hn : 0 ≤ q T := div_nonneg ht (by linarith)
      apply lt_of_lt_of_le _ (le_max_left _ _)
      linarith only [hs, q_mono (show 1-u ≤ r by linarith) hr', hn]

end SixCover.Right
