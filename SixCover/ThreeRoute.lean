import SixCover.ThreeCenter
import SixCover.Top

/-! Reduction of the three-midpoint orientation to the upper halves of the sides. -/
noncomputable section
namespace SixCover
namespace Three

variable {A B D E C F : Square}

lemma Layout.order (p : Layout A B D E C F) :
    Base A B D E C F ∨ Base A B D E F C := by
  by_cases hc : hits C
  · exact .inr (p.exchange.toBase (fun h => p.unique_bottom hc h))
  · exact .inl (p.toBase hc)

lemma Base.center (p : Base A B D E C F) : C.Contains 0 0 := by
  rcases p.cover 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) with k|k|k|k|k|k
  · exact (p.noA k).elim
  · exact (off_right p.b p.br (by norm_num) le_rfl k).elim
  · exact (off_right p.d p.tr (by norm_num) le_rfl k).elim
  · exact (p.noE k).elim
  · exact k
  · exact (center_exclusion p k).elim

lemma Base.no_sides (p : Base A B D E C F) (hl : 2 ≤ lef A + lef E)
    (hr : B.Contains 1 0 → 2 ≤ rig B + rig D) : False := by
  have ht := top_join p p.center (center_exclusion p)
  have h : 2 ≤ rig B + rig D :=
    p.mr.elim hr (p.lower_join (center_exclusion p) ht hl)
  exact Joined.impossible ⟨p,hl,ht,h⟩

lemma from_frame (p : Frame A B D E C F) (hB : Free A B D E 0 (-1))
    (h₁ : A.Contains (-1) 0) (h₄ : E.Contains 0 1)
    (hr : B.Contains 1 0 ∨ D.Contains 1 0) :
    Base A B D E C F ∨ Base A B D E F C := by
  have layout : Layout A B D E C F :=
    ⟨⟨p.a,p.b,p.d,p.e,p.bl,p.br,p.tr,p.tl,hB,h₁,h₄,hr⟩,p.c,p.f,p.cover⟩
  exact layout.order

end Three
end SixCover
