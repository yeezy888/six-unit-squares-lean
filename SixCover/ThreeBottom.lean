import SixCover.ThreeGap

/-! The lower right gap, reflected to the lower left gap in section 6. -/
noncomputable section
namespace SixCover.Three
variable {A B D E C F : Square}

theorem Base.lower_join (p : Base A B D E C F) (hf : ¬ F.Contains 0 0)
    (ht : 2 ≤ top D + top E) (hl : 2 ≤ lef A + lef E) (hm : D.Contains 1 0) :
    2 ≤ rig B + rig D := by
  by_contra! hr
  let a := p.legA
  let b := p.legD hm
  let e := p.legE
  have h₁ : 0 ≤ rig D-1 := b.e0
  have chain : 1-bot A > lef A-1 ∧ lef A-1 ≥ 1-lef E ∧
      1-lef E > top E-1 ∧ top E-1 ≥ 1-top D ∧ 1-top D > rig D-1 := by
    exact ⟨by linarith only [a.cost,a.e0,a.t0],by linarith only [hl],
      by linarith only [e.cost,e.e0,e.t0],by linarith only [ht],
      by linarith only [b.cost,b.e0,b.t0]⟩
  apply vertical_gap C.flipX F.flipX (1-rig B) (1-bot A) (lef A-1) (alpha A)
    (1-lef E) (top E-1) (alpha E) (1-top D) (rig D-1)
  refine ⟨p.c,p.f,h₁,chain,a.cost',by linarith only [e.cost,e.e0],a.d1,
    by linarith only [hr],?_,by simpa using p.bottom,by simpa [neg_sub] using p.endA,?_,?_⟩
  · intro t ht ht'
    have h₀ : -1 ≤ -t := by linarith only [ht',rig₀ B]
    have h₂ : -t ≤ 1 := by linarith only [ht,h₁]
    simp only [Square.flipX_mem,neg_neg]
    rcases p.cover 1 (-t) (by norm_num) le_rfl h₀ h₂ with H|H|H|H|H|H
    · exact (no_right p.a p.bl H).elim
    · linarith only [(rightB p.br).2 _ h₀ h₂ H,ht']
    · linarith only [(rightD p.tr).2 _ h₀ h₂ H,ht]
    · exact (no_right p.e p.tl H).elim
    · exact .inl H
    · exact .inr H
  · intro y hy hy'
    simp only [Square.flipX_mem,neg_zero]
    rcases p.cover 0 y (by norm_num) (by norm_num) (by linarith) (by linarith only [e.t0,hy'])
      with H|H|H|H|H|H
    · exact (p.noA H).elim
    · exact (off_bottom p.b p.br (by norm_num) hy.le H).elim
    · exact (miss_axis_top p.d p.tr hm (by norm_num) H).elim
    · linarith only [p.axisE H,hy']
    · exact H
    · exact (hf (midV p.bottom H (by norm_num) hy.le)).elim
  · intro x hx hx'
    simp only [Square.flipX_mem]
    rcases p.cover (-x) 0 (by linarith only [hx',a.t0]) (by linarith) (by norm_num) (by norm_num)
      with H|H|H|H|H|H
    · linarith only [p.axisA H,hx']
    · exact (off_right p.b p.br (by norm_num) (by linarith) H).elim
    · exact (off_right p.d p.tr (by norm_num) (by linarith) H).elim
    · exact (p.noE H).elim
    · exact .inl H
    · exact .inr H

end SixCover.Three
