import SixCover.SideScalar
import SixCover.SideCosts
import SixCover.SideBottom
import SixCover.ThreeSide
import SixCover.ThreeReflect

/-! Section 6. A gap on the upper half of either vertical edge is impossible. -/
noncomputable section
namespace SixCover.Three
variable {A B D E C F : Square}

namespace Side
theorem Setup.impossible (p : Setup A B D E C F) : False := by
  obtain ⟨d,hd⟩ := p.down
  obtain ⟨η,hη,hη',hr,hu,h₁,h₂⟩ :=
    angle p.c p.leg.e0 p.right.1 p.left.1 p.left.2 p.right.2.2.1 (up_pt p.center) hd.2.2.1
  have hre : rt C + gain E < 1 := by linarith only [p.small_right,p.small_gain]
  obtain ⟨hb,hs⟩ := cost p.toFrame p.ma p.mr p.f₀ p.fL p.fR p.right hd (p.joined_axes hd)
    hre p.top_lower p.right_length (by linarith only [p.leg.d0])
  exact obstruction p.leg p.right.1 p.small_right (show 0 ≤ gain E from le_max_right _ _)
    hη hη' hr (by linarith only [p.upper_length,h₁,hu])
    (by linarith only [p.upper_length,h₂,hu]) hb hs
end Side

theorem upper_join (p : Base A B D E C F) (hc : C.Contains 0 0) (hf : ¬ F.Contains 0 0)
    (ht : 2 ≤ top D + top E) : 2 ≤ lef A + lef E ∧ (B.Contains 1 0 → 2 ≤ rig B + rig D) :=
  ⟨le_of_not_gt (fun h => (direct_side p hc hf ht h).impossible),
    fun hm => le_of_not_gt (fun h => (reflected_side p hc hf ht hm h).impossible)⟩

theorem side_join (p : Base A B D E C F) (hc : C.Contains 0 0) (hf : ¬ F.Contains 0 0)
    (ht : 2 ≤ top D + top E) : 2 ≤ lef A + lef E ∧ 2 ≤ rig B + rig D := by
  obtain ⟨hl,hr⟩ := upper_join p hc hf ht
  exact ⟨hl,p.mr.elim hr (p.lower_join hf ht hl)⟩

end SixCover.Three
