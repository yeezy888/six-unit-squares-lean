import SixCover.Cyc4Bounds

/-! Section 2, exclusion of the forward cyclic assignment. -/

noncomputable section
namespace SixCover
namespace Cyc4.Net
variable {C F : Square} {i j k l : Leg}
variable (p : Net C F i j k l)
include p

theorem no_three (hb : i.e < j.d) (hr : j.e < k.d) (ht : k.e < l.d) : False := by
  rcases p.b.hit hb with hc|hf
  · have h₂ := (p.r.hit hr).resolve_left (p.center_unique hc)
    have h₃ := (p.t.hit ht).resolve_left (Hit.opp p.c hc)
    exact p.turn.free_unique h₂ h₃
  · have h₂ := (p.r.hit hr).resolve_right (p.free_unique hf)
    have h₃ := (p.t.hit ht).resolve_right (Hit.opp p.f hf)
    exact p.turn.center_unique h₂ h₃

theorem two_opposite (hb : i.e < j.d) (ht : k.e < l.d) : False := by
  have r := le_of_not_gt (fun hr => p.no_three hb hr ht)
  have s := le_of_not_gt (fun hs => p.turn.turn.no_three ht hs hb)
  rcases p.b.hit hb with hc|hf
  · have h₃ := (p.t.hit ht).resolve_left (Hit.opp p.c hc)
    have hn : ¬ Hit F i j := fun h => Hit.opp p.f h h₃
    exact opposite p.c p.f p.axis (p.b.ends hb hn)
      (p.t.swap.ends ht (Hit.opp p.c hc)) r s
  · have h₃ := (p.t.hit ht).resolve_right (Hit.opp p.f hf)
    have hn : ¬ Hit C i j := fun h => Hit.opp p.c h h₃
    exact opposite p.f p.c (fun t u v => (p.axis t u v).symm) (p.b.swap.ends hb hn)
      (p.t.ends ht (Hit.opp p.f hf)) r s

theorem two_joined (hb : i.e < j.d) (r : k.d ≤ j.e) (t : l.d ≤ k.e) : False := by
  rcases p.p3 with hc|hf
  · apply adjacent p.f p.c (fun z u v => (p.axis z u v).symm) hc p.b.swap hb p.s.swap _ r t
    intro h h'
    exact p.turn.turn.turn.free_unique h' (by simpa [Hit,rot] using h)
  · apply adjacent p.c p.f p.axis hf p.b hb p.s _ r t
    intro h h'
    exact p.turn.turn.turn.center_unique h' (by simpa [Hit,rot] using h)

theorem bottom (hb : i.e < j.d) : False := by
  have t := le_of_not_gt (p.two_opposite hb)
  rcases le_or_gt k.d j.e with r|r
  · exact p.two_joined hb r t
  · exact p.turn.two_joined r t (le_of_not_gt (p.turn.two_opposite r))

theorem impossible : False := by
  have b := le_of_not_gt p.bottom
  have r := le_of_not_gt p.turn.bottom
  have t := le_of_not_gt p.turn.turn.bottom
  have s := le_of_not_gt p.turn.turn.turn.bottom
  linarith only [b,r,t,s,i.de,j.de,k.de,l.de]

end Cyc4.Net

/-- A normalized six-square cover cannot assign the four midpoints cyclically
to their preceding corners. No exclusivity of the midpoint owners is assumed. -/
theorem cyclic_std {A B D E C F : Square} (p : Frame A B D E C F)
    (h₁ : A.Contains 0 (-1)) (h₂ : B.Contains 1 0) (h₃ : D.Contains 0 1)
    (h₄ : E.Contains (-1) 0) : False := by
  obtain ⟨_,_,_,_,h⟩ := Cyc4.net p h₁ h₂ h₃ h₄
  exact h.impossible

end SixCover
