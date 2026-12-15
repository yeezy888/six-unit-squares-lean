import SixCover.OppHalf

/-! Opposite missing midpoints. The two endpoints of the gap on the right
and the right endpoint of the central horizontal chord must lie in F. -/
noncomputable section
namespace SixCover
namespace Opp
open Three
variable {A B D E C F : Square} {l k u v r : ℝ}

lemma parameters (hw : C.w < 1) (hs : C.s ≤ C.c) (hC : C.Contains (-1) 0)
    (hr : 0 ≤ r) (hpr : C.Contains r 0) (s : Slice C l u) (t : Slice C.flipY k v) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 0.415 ∧ k+u < a ∧ l+v < g a ∧ r < delta a := by
  have h₁ : C.c*(1+r) < 1 := by linarith only [(Projection.widths hw hpr hC).1]
  have h₂ : C.s*(1+r) < 1 := by linarith only [(Projection.widths hw hC hpr).2]
  obtain ⟨_,_,_,a,_,ha,ha',ac,as'⟩ := Corner.half_angle C.hc C.hs C.hcs hr h₁ h₂
  have cap : a ≤ 0.415 := by
    have w := mul_le_mul_of_nonneg_right hs (show 0 ≤ 1+a^2 by positivity)
    nlinarith only [w,ac,as',sq_nonneg (a-0.415)]
  have tk : C.Contains (-1) (-k) := by simpa using t.pl
  have tv : C.Contains 0 (-v) := by simpa using t.pu
  have e : C.c+C.s*(k+u) < 1 := by linarith only [(Projection.widths hw s.pu tk).1]
  have f : C.s+C.c*(l+v) < 1 := by linarith only [(Projection.widths hw s.pl tv).2]
  have hc : C.c < 1 := by linarith only [h₁,mul_nonneg C.hc hr]
  have hz : C.s < 1 := by linarith only [h₂,mul_nonneg C.hs hr]
  have b := Corner.leg_bounds (e:=0) (d:=1-(l+v)) ha ha' ac as'
    (by linarith only [hc]) (by linarith only [hz]) (by linarith only [f]) e
  exact ⟨a,ha,cap,b.2.2.1,by linarith only [b.2.2.2.2],
    (Corner.leg_bounds (d:=1) ha ha' ac as' h₁ h₂ (by linarith only [h₂]) e).1⟩

lemma right_gap (p : Frame A B D E C F) (hC : C.Contains (-1) 0)
    (hR : Free A B D E 1 0) :
    F.Contains 1 (rig B.flipY-1) ∧ F.Contains 1 (1-rig D) := by
  have top := rightD p.tr
  have hb : B.flipY.Contains 1 1 := by simpa using p.br
  have bot := rightD hb
  have hi : 0 < 1-rig D :=
    lt_of_not_ge (fun h => hR.2.2.1 (midV top.1 p.tr h (by norm_num)))
  have lo : rig B.flipY-1 < 0 := by
    by_contra! t
    have f : B.flipY.Contains 1 0 := midV bot.1 hb (by linarith) (by norm_num)
    exact hR.2.1 (by simpa using f)
  apply limits (closedV F 1) (lo.trans hi)
  intro y hy hz
  have hl : -1 ≤ y := by linarith only [hy,rig₀ B.flipY]
  have hu : y ≤ 1 := by linarith only [hz,rig₀ D]
  rcases p.cover 1 y (by norm_num) le_rfl hl hu with h|h|h|h|h|h
  · exact (no_right p.a p.bl h).elim
  · have e := bot.2 (-y) (by linarith) (by linarith) (by simpa using h)
    linarith only [hy,e]
  · exact (hz.not_ge (top.2 y hl hu h)).elim
  · exact (no_right p.e p.tl h).elim
  · exact (no_right p.c hC h).elim
  · exact h

lemma central (p : Frame A B D E C F) (hr : 0 ≤ r) (hu : r < 1)
    (hmax : ∀ x, x ≤ 1 → C.Contains x 0 → x ≤ r)
    (hn : ¬ D.Contains r 0) (hk : ¬ B.Contains r 0) : F.Contains r 0 := by
  have hc : IsClosed {x | B.Contains x 0 ∨ D.Contains x 0 ∨ F.Contains x 0} :=
    (closedH B 0).union ((closedH D 0).union (closedH F 0))
  have e := limits hc hu (by
    intro x hx ht
    have h0 := hr.trans hx.le
    rcases p.cover x 0 (by linarith) ht.le (by norm_num) (by norm_num) with h|h|h|h|h|h
    · exact (off_left p.a p.bl (by norm_num) h0 h).elim
    · exact .inl h
    · exact .inr (.inl h)
    · exact (off_left p.e p.tl (by norm_num) h0 h).elim
    · exact (hx.not_ge (hmax x ht.le h)).elim
    · exact .inr (.inr h))
  exact (e.1.resolve_left hk).resolve_left hn

lemma oriented (p : Frame A B D E C F)
    (hC : C.Contains (-1) 0) (hF : F.Contains 1 0)
    (hL : Free A B D E (-1) 0) (hR : Free A B D E 1 0)
    (ht : E.Contains 0 1 ∨ D.Contains 0 1) (hb : A.Contains 0 (-1) ∨ B.Contains 0 (-1))
    (hs : C.s ≤ C.c) : False := by
  obtain ⟨r,hr,_,hpr,hm⟩ := max_on (closedH C 0) p.center (by norm_num : (0:ℝ) ≤ 1)
  obtain ⟨l,u,s⟩ := slice hC p.center
  obtain ⟨k,v,t⟩ := slice (C:=C.flipY) (by simpa using hC) (by simpa using p.center)
  obtain ⟨a,ha,ha',h₁,h₂,h₃⟩ := parameters p.c hs hC hr hpr s t
  obtain ⟨s₁,n₁⟩ := half p hC hF hL hR ht s hr hpr
  obtain ⟨s₂,n₂⟩ := half p.flipY (by simpa using hC) (by simpa using hF)
    (by simp [Free] at hL ⊢; tauto) (by simp [Free] at hR ⊢; tauto)
    (by simpa using hb) t hr (by simpa using hpr)
  have h1 : r < 1 := by linarith only [axial_lt p hC s hr hpr,s.l0,s.u0]
  have z := central p hr h1 hm n₁ (by simpa using n₂)
  obtain ⟨x,y⟩ := right_gap p hC hR
  apply obstruction ha ha' s.l0 t.l0 s.u0 t.u0 h₁ h₂ h₃ s₁ s₂
  · have w := Chords.triangle p.f z x y
    linarith only [w,le_abs_self ((1-r)*(1-rig D-0)-(1-r)*(rig B.flipY-1-0))]
  · have w := diameter p.f y x
    unfold rho at w
    linarith only [w]
end Opp

theorem opposite_std {A B D E C F : Square} (p : Frame A B D E C F)
    (hC : C.Contains (-1) 0) (hF : F.Contains 1 0)
    (hL : Free A B D E (-1) 0) (hR : Free A B D E 1 0)
    (ht : E.Contains 0 1 ∨ D.Contains 0 1) (hb : A.Contains 0 (-1) ∨ B.Contains 0 (-1)) : False := by
  rcases le_total C.s C.c with h|h
  · exact Opp.oriented p hC hF hL hR ht hb h
  · exact Opp.oriented p.flipY (by simpa using hC) (by simpa using hF)
      (by simp [Free] at hL ⊢; tauto) (by simp [Free] at hR ⊢; tauto)
      (by simpa using hb) (by simpa using ht) h
end SixCover
