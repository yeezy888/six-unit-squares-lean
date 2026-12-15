import SixCover.ThreeBottom
import SixCover.AdjLengths

/-! Covering-length inequalities when the bottom square contains the centre.
Only the two positive half-axes are charged to the bottom square. -/
noncomputable section
namespace SixCover.Three
variable {Q A B D E C F : Square} {x y r d z h T : ℝ}

def up (Q : Square) := Adj.ver Q 0
def rt (Q : Square) := Adj.hor Q 0
def lt (Q : Square) := rt Q.flipX

lemma up₀ (Q : Square) : 0 ≤ up Q := Adj.ver_nn _ _
lemma rt₀ (Q : Square) : 0 ≤ rt Q := Adj.hor_nn _ _
lemma lt₀ (Q : Square) : 0 ≤ lt Q := rt₀ _
lemma up₁ (Q : Square) : up Q ≤ 1 := by
  simpa only [Adj.swap_hor,up] using Adj.hor_le Q.swap 0
lemma rt₁ (Q : Square) : rt Q ≤ 1 := Adj.hor_le _ _
lemma lt₁ (Q : Square) : lt Q ≤ 1 := rt₁ _
lemma up_pt (h : Q.Contains 0 0) : Q.Contains 0 (up Q) := Adj.start_v h
lemma rt_pt (h : Q.Contains 0 0) : Q.Contains (rt Q) 0 := Adj.start_h h
lemma lt_pt (h : Q.Contains 0 0) : Q.Contains (-lt Q) 0 := by
  have k := rt_pt (Q:=Q.flipX) (by simpa using h)
  simpa [lt] using k

lemma rt_max (h : Q.Contains 0 0) (hx : 0 ≤ x) (hx' : x ≤ 1) (k : Q.Contains x 0) :
    x ≤ rt Q := by
  simpa [rt,Adj.hor] using (Seg.start (closedH Q 0) (by norm_num : (0:ℝ) ≤ 1)
    h).2.2 x hx hx' k

lemma no_axis_right (hw : Q.w < 1) (hx : 0 ≤ x) (k : Q.Contains (-x) 0) (h : Q.Contains 1 y) :
    Q.Contains 0 0 := by
  have hc := Q.hc
  have hs := Q.hs
  have c₁ : Q.c ≤ 1 := by nlinarith only [Q.hcs,sq_nonneg Q.s]
  have s₁ : Q.s ≤ 1 := by nlinarith only [Q.hcs,sq_nonneg Q.c]
  have cpos : 0 < Q.c := by
    by_contra! H
    have h₀ := le_antisymm H hc
    have h₁ : Q.s = 1 := by nlinarith only [Q.hcs,hs,h₀]
    have w := (Projection.widths hw k h).2
    rw [h₀,h₁] at w
    linarith only [w,hx]
  have spos : 0 < Q.s := by
    by_contra! H
    have h₀ := le_antisymm H hs
    have h₁ : Q.c = 1 := by nlinarith only [Q.hcs,hc,h₀]
    have w := (Projection.widths hw h k).1
    rw [h₀,h₁] at w
    linarith only [w,hx]
  have hp : 0 < Q.c+Q.s*y := by
    apply pos_of_mul_pos_right _ hc
    linarith only [Q.hcs,s₁,mul_lt_mul_of_pos_left (Projection.widths hw k h).2 spos,
      mul_nonneg (sq_nonneg Q.s) hx]
  have hq : 0 < Q.s-Q.c*y := by
    apply pos_of_mul_pos_right _ hs
    linarith only [Q.hcs,c₁,mul_lt_mul_of_pos_left (Projection.widths hw h k).1 cpos,
      mul_nonneg (sq_nonneg Q.c) hx]
  exact ⟨by linarith only [k.1,mul_nonneg hc hx],by linarith only [h.2.1,hp],
    by linarith only [h.2.2.1,hq],by linarith only [k.2.2.2,mul_nonneg hs hx]⟩

lemma rt_hor {Q : Square} : rt Q ≤ mid Q := by
  rcases le_or_gt (rt Q) 0 with H|H
  · exact H.trans (mid₀ Q)
  obtain ⟨l,r,hl,hlr,hr,L,R,eq⟩ := Adj.h_endpoints H
  have hl' : -1 ≤ l := by linarith only [hl]
  obtain ⟨s,t,_,_,_,_,_,he,hst⟩ := Seg.ends (closedH Q 0) ⟨l,hl',hlr.trans hr,L⟩
  change mid Q = _ at he
  change rt Q = _ at eq
  linarith only [eq,he,(hst _ hl' (hlr.trans hr) L).1,(hst _ (hl'.trans hlr) hr R).2]

lemma up_pair (hw : Q.w < 1) (ho : Q.Contains 1 1) (hr : rig Q ≤ 1) :
    rig Q+up Q ≤ 1 := by
  rcases le_or_gt (up Q) 0 with H|H
  · linarith only [H,hr]
  have H' : 0 < Adj.hor Q.swap 0 := by simpa [up] using H
  obtain ⟨l,r,_,_,_,L,R,eq⟩ := Adj.h_endpoints H'
  have L' : Q.Contains 0 l := by simpa using L
  have R' : Q.Contains 0 r := by simpa using R
  have he : up Q = r-l := by simpa [up] using eq
  have A : Q.Contains (0+1) (1-rig Q) := by simpa using (rightD ho).1
  have B : Q.Contains (0+1) 1 := by simpa using ho
  linarith only [he,Chords.vertical hw L' R' A B]

lemma Outline.gridB (p : Outline A B D E) : rig B+bot B+rt B < 2 := by
  by_cases H : B.Contains 1 0
  · linarith only [(p.legB H).cost,(p.legB H).e0,p.midB H,rt_hor (Q:=B)]
  · have h : rig B-1 < 0 := by
      by_contra! k
      exact H (midV p.br (rightB p.br).1 (by norm_num) k)
    linarith only [p.costB,h,le_max_right (rig B-1) 0,rt_hor (Q:=B)]

lemma Outline.gridD (p : Outline A B D E) : rig D+top D+rt D+up D ≤ 2 := by
  by_cases H : D.Contains 1 0
  · have h : up D = 0 := Seg.empty (fun _ _ _ => miss_axis_top p.d p.tr H (by norm_num))
    linarith only [h,(p.legD H).cost,(p.legD H).e0,p.midD H,rt_hor (Q:=D)]
  · have hr : rig D ≤ 1 := by
      by_contra! k
      exact H (midV (rightD p.tr).1 p.tr (by linarith) (by norm_num))
    rcases le_total (top D) 1 with ht|ht
    · have hm := p.midD' (sub_nonneg.mpr ht) (by linarith)
      linarith only [hm,rt_hor (Q:=D),up_pair p.d p.tr hr]
    · have hh := midH (topD p.tr).1 p.tr (show 1-top D ≤ 0 by linarith) (by norm_num)
      have hm : rt D = 0 := Seg.empty (fun _ _ _ => miss_middle p.d p.tr hh (by norm_num))
      have leg : Leg D.swap.flipY (top D-1) (1-rig D) (beta D) :=
        get_leg p.d (by simpa using p.tr) (by simpa [neg_sub] using (topD p.tr).1)
          (by simpa using (rightD p.tr).1) (by linarith) (by linarith only [rig₀ D])
      have H' : D.swap.flipY.Contains (1-up D) 0 := by
        have k := Adj.finish_h (Q:=D.swap) (z:=0) (by simpa using hh)
        simpa [up] using k
      linarith only [leg.axis _ H',leg.cost,leg.e0,hm]

lemma Outline.upE (p : Outline A B D E) : up E ≤ alpha E := by
  have v : E.Contains 0 (1-up E) := by
    have k := Adj.finish_h (Q:=E.swap) (z:=0) (by simpa using p.me)
    simpa [up] using k
  linarith only [p.axisE v]

structure Shared (A B D E C F : Square) : Prop extends Base A B D E C F where
  fo : F.Contains 0 0

namespace Shared
variable (p : Shared A B D E C F)
include p

lemma noFR : ¬ F.Contains 1 y := by
  intro H
  have ht := Chords.triangle p.f p.bottom p.fo H
  norm_num at ht

lemma noFL : ¬ F.Contains (-1) y := by
  intro H
  have ht := Chords.triangle p.f p.bottom p.fo H
  norm_num at ht

lemma charge : (2-bot A-bot B)+rt F+up F < 1 := by
  have k : F.Contains (-(1-bot A)) (-1) := by simpa [neg_sub] using p.endA
  linarith only [Axial.bottom p.f (sub_nonneg.mpr p.bot_lt.le) (up₀ F) p.bottom p.endB k
    (rt_pt p.fo) (up_pt p.fo)]

lemma left : C.Contains (-(1-alpha A)) 0 := by
  have ha := p.legA.t0
  have ha' := p.legA.t1
  rcases p.cover (-(1-alpha A)) 0 (by linarith) (by linarith) (by norm_num) (by norm_num)
    with H|H|H|H|H|H
  · linarith only [p.axisA H]
  · exact (off_right p.b p.br (by norm_num) (by linarith) H).elim
  · exact (off_right p.d p.tr (by norm_num) (by linarith) H).elim
  · exact (p.noE H).elim
  · exact H
  · have h := Chords.horizontal p.f p.endA p.endB
      (show F.Contains (-(1-alpha A)) (-1+1) by simpa using H)
      (show F.Contains 0 (-1+1) by simpa using p.fo)
    linarith only [h,p.legA.cost,p.legA.e0,p.bot_lt]

lemma right_side : 2 ≤ rig B+rig D+rig C := by
  have h (y : ℝ) (hy : -1 ≤ y) (hy' : y ≤ 1) : B.Contains 1 y ∨ D.Contains 1 y ∨ C.Contains 1 y := by
    rcases p.cover 1 y (by norm_num) le_rfl hy hy' with H|H|H|H|H|H
    · exact (no_right p.a p.bl H).elim
    · exact .inl H
    · exact .inr (.inl H)
    · exact (no_right p.e p.tl H).elim
    · exact .inr (.inr H)
    · exact (p.noFR H).elim
  unfold rig ver
  linarith only [Seg.cover3 (closedV B 1) (closedV D 1) (closedV C 1) h]

lemma left_side : 2 ≤ lef A+lef E+lef C := by
  have h (y : ℝ) (hy : -1 ≤ y) (hy' : y ≤ 1) : A.Contains (-1) y ∨ E.Contains (-1) y ∨ C.Contains (-1) y := by
    rcases p.cover (-1) y le_rfl (by norm_num) hy hy' with H|H|H|H|H|H
    · exact .inl H
    · exact (no_left p.b p.br H).elim
    · exact (no_left p.d p.tr H).elim
    · exact .inr (.inl H)
    · exact .inr (.inr H)
    · exact (p.noFL H).elim
  unfold lef ver
  linarith only [Seg.cover3 (closedV A (-1)) (closedV E (-1)) (closedV C (-1)) h]

lemma top_side : 2 ≤ top D+top E+top C := by
  have h (x : ℝ) (hx : -1 ≤ x) (hx' : x ≤ 1) : D.Contains x 1 ∨ E.Contains x 1 ∨ C.Contains x 1 := by
    rcases p.cover x 1 hx hx' (by norm_num) le_rfl with H|H|H|H|H|H
    · exact (no_above p.a p.bl H).elim
    · exact (no_above p.b p.br H).elim
    · exact .inl H
    · exact .inr (.inl H)
    · exact .inr (.inr H)
    · exact (no_above p.f p.bottom H).elim
  unfold top hor
  linarith only [Seg.cover3 (closedH D 1) (closedH E 1) (closedH C 1) h]

lemma right_cost : 1 ≤ rt B+rt D+rt C+rt F := by
  have h (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
      B.Contains x 0 ∨ D.Contains x 0 ∨ C.Contains x 0 ∨ F.Contains x 0 := by
    rcases p.cover x 0 (by linarith) hx' (by norm_num) (by norm_num) with H|H|H|H|H|H
    · exact (off_left p.a p.bl (by norm_num) hx H).elim
    · exact .inl H
    · exact .inr (.inl H)
    · exact (p.noE H).elim
    · exact .inr (.inr (.inl H))
    · exact .inr (.inr (.inr H))
  unfold rt Adj.hor
  linarith only [Seg.cover4 (closedH B 0) (closedH D 0) (closedH C 0) (closedH F 0) h]

lemma upper_cost : 1 ≤ up D+up E+up C+up F := by
  have h (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 1) :
      D.Contains 0 y ∨ E.Contains 0 y ∨ C.Contains 0 y ∨ F.Contains 0 y := by
    rcases p.cover 0 y (by norm_num) (by norm_num) (by linarith) hy' with H|H|H|H|H|H
    · exact (p.noA H).elim
    · exact (off_bottom p.b p.br (by norm_num) hy H).elim
    · exact .inl H
    · exact .inr (.inl H)
    · exact .inr (.inr (.inl H))
    · exact .inr (.inr (.inr H))
  unfold up Adj.ver
  linarith only [Seg.cover4 (closedV D 0) (closedV E 0) (closedV C 0) (closedV F 0) h]

end Shared
end SixCover.Three
