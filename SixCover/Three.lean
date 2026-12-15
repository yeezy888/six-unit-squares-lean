import SixCover.ThreeRoute
import SixCover.Side

/-!
Three covered midpoints, with only the bottom midpoint free of all corners.
The residual squares are relabelled according to their bottom incidences.
The left, top and right joins are extracted before the five-point analysis.
-/
noncomputable section
namespace SixCover
variable {A B D E C F : Square}

namespace Three

theorem Base.joined (p : Base A B D E C F) : Joined A B D E C F := by
  have hc := p.center
  have hf := center_exclusion p
  have ht := top_join p hc hf
  obtain ⟨hl,hr⟩ := upper_join p hc hf ht
  exact ⟨p,hl,ht,p.mr.elim hr (p.lower_join hf ht hl)⟩

end Three

theorem three_std (p : Frame A B D E C F) (hB : Free A B D E 0 (-1))
    (h₁ : A.Contains (-1) 0) (h₄ : E.Contains 0 1)
    (hr : B.Contains 1 0 ∨ D.Contains 1 0) : False := by
  rcases Three.from_frame p hB h₁ h₄ hr with h|h
  · exact h.joined.impossible
  · exact h.joined.impossible

end SixCover
