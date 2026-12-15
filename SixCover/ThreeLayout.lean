import SixCover.ThreeBase
import SixCover.AdjCover

/-! Outer chords and the unique residual square on the bottom edge. -/
noncomputable section
namespace SixCover.Three

variable {Q A B D E C F : Square} {x y a b e d z t r : ℝ}

def hor (Q : Square) (y : ℝ) := Seg.len (fun x => Q.Contains x y) (-1) 1
def ver (Q : Square) (x : ℝ) := Seg.len (Q.Contains x) (-1) 1
def bot (Q : Square) := hor Q (-1)
def top (Q : Square) := hor Q 1
def lef (Q : Square) := ver Q (-1)
def rig (Q : Square) := ver Q 1
def mid (Q : Square) := hor Q 0
def vert (Q : Square) := ver Q 0
def alpha (Q : Square) := Q.c/(1+Q.s)
def beta (Q : Square) := Q.s/(1+Q.c)
def hits (Q : Square) := ∃ x : ℝ, Q.Contains x (-1)
def low (Q : Square) := ∀ x y, Q.Contains x y → y < 0

lemma bot₀ (Q : Square) : 0 ≤ bot Q := Seg.nonneg _ _ _
lemma top₀ (Q : Square) : 0 ≤ top Q := Seg.nonneg _ _ _
lemma lef₀ (Q : Square) : 0 ≤ lef Q := Seg.nonneg _ _ _
lemma rig₀ (Q : Square) : 0 ≤ rig Q := Seg.nonneg _ _ _
lemma mid₀ (Q : Square) : 0 ≤ mid Q := Seg.nonneg _ _ _
lemma vert₀ (Q : Square) : 0 ≤ vert Q := Seg.nonneg _ _ _

structure Outline (A B D E : Square) : Prop where
  a : A.w < 1
  b : B.w < 1
  d : D.w < 1
  e : E.w < 1
  bl : A.Contains (-1) (-1)
  br : B.Contains 1 (-1)
  tr : D.Contains 1 1
  tl : E.Contains (-1) 1
  gap : Free A B D E 0 (-1)
  ma : A.Contains (-1) 0
  me : E.Contains 0 1
  mr : B.Contains 1 0 ∨ D.Contains 1 0

/-- No choice between the two residual squares has been made yet. -/
structure Layout (A B D E C F : Square) : Prop extends Outline A B D E where
  c : C.w < 1
  f : F.w < 1
  cover : ∀ x y : ℝ, -1 ≤ x → x ≤ 1 → -1 ≤ y → y ≤ 1 →
    A.Contains x y ∨ B.Contains x y ∨ D.Contains x y ∨ E.Contains x y ∨ C.Contains x y ∨ F.Contains x y

structure Base (A B D E C F : Square) : Prop extends Layout A B D E C F where
  dry : ¬ hits C
  bottom : F.Contains 0 (-1)
  endA : F.Contains (bot A-1) (-1)
  endB : F.Contains (1-bot B) (-1)

lemma botA (h : A.Contains (-1) (-1)) : A.Contains (bot A-1) (-1) ∧
    ∀ x, -1 ≤ x → x ≤ 1 → A.Contains x (-1) → x ≤ bot A-1 := by
  obtain ⟨_,k,H⟩ := Seg.start (closedH A (-1)) (by norm_num : (-1:ℝ) ≤ 1) h
  rw [show -1+Seg.len (fun x => A.Contains x (-1)) (-1) 1 = bot A-1 by unfold bot hor; ring] at k H
  exact ⟨k,H⟩

lemma botB (h : B.Contains 1 (-1)) : B.Contains (1-bot B) (-1) ∧
    ∀ x, -1 ≤ x → x ≤ 1 → B.Contains x (-1) → 1-bot B ≤ x := by
  exact (Seg.finish (closedH B (-1)) (by norm_num : (-1:ℝ) ≤ 1) h).2

lemma topE (h : E.Contains (-1) 1) : E.Contains (top E-1) 1 ∧
    ∀ x, -1 ≤ x → x ≤ 1 → E.Contains x 1 → x ≤ top E-1 := by
  obtain ⟨_,k,H⟩ := Seg.start (closedH E 1) (by norm_num : (-1:ℝ) ≤ 1) h
  rw [show -1+Seg.len (fun x => E.Contains x 1) (-1) 1 = top E-1 by unfold top hor; ring] at k H
  exact ⟨k,H⟩

lemma topD (h : D.Contains 1 1) : D.Contains (1-top D) 1 ∧
    ∀ x, -1 ≤ x → x ≤ 1 → D.Contains x 1 → 1-top D ≤ x := by
  exact (Seg.finish (closedH D 1) (by norm_num : (-1:ℝ) ≤ 1) h).2

lemma leftA (h : A.Contains (-1) (-1)) : A.Contains (-1) (lef A-1) ∧
    ∀ y, -1 ≤ y → y ≤ 1 → A.Contains (-1) y → y ≤ lef A-1 := by
  obtain ⟨_,k,H⟩ := Seg.start (closedV A (-1)) (by norm_num : (-1:ℝ) ≤ 1) h
  rw [show -1+Seg.len (A.Contains (-1)) (-1) 1 = lef A-1 by unfold lef ver; ring] at k H
  exact ⟨k,H⟩

lemma leftE (h : E.Contains (-1) 1) : E.Contains (-1) (1-lef E) ∧
    ∀ y, -1 ≤ y → y ≤ 1 → E.Contains (-1) y → 1-lef E ≤ y := by
  exact (Seg.finish (closedV E (-1)) (by norm_num : (-1:ℝ) ≤ 1) h).2

lemma rightB (h : B.Contains 1 (-1)) : B.Contains 1 (rig B-1) ∧
    ∀ y, -1 ≤ y → y ≤ 1 → B.Contains 1 y → y ≤ rig B-1 := by
  obtain ⟨_,k,H⟩ := Seg.start (closedV B 1) (by norm_num : (-1:ℝ) ≤ 1) h
  rw [show -1+Seg.len (B.Contains 1) (-1) 1 = rig B-1 by unfold rig ver; ring] at k H
  exact ⟨k,H⟩

lemma rightD (h : D.Contains 1 1) : D.Contains 1 (1-rig D) ∧
    ∀ y, -1 ≤ y → y ≤ 1 → D.Contains 1 y → 1-rig D ≤ y := by
  exact (Seg.finish (closedV D 1) (by norm_num : (-1:ℝ) ≤ 1) h).2

namespace Outline
variable (p : Outline A B D E)
include p

lemma legA : Leg A.flipX (lef A-1) (1-bot A) (alpha A) :=
  get_leg p.a (by simpa using p.bl) (by simpa using (leftA p.bl).1)
    (by simpa [neg_sub] using (botA p.bl).1)
    ((leftA p.bl).2 _ (by norm_num) (by norm_num) p.ma) (by linarith only [bot₀ A])

lemma legB (h : B.Contains 1 0) : Leg B (rig B-1) (1-bot B) (beta B) :=
  get_leg p.b p.br (rightB p.br).1 (botB p.br).1
    ((rightB p.br).2 _ (by norm_num) (by norm_num) h) (by linarith only [bot₀ B])

lemma legD (h : D.Contains 1 0) : Leg D.flipY (rig D-1) (1-top D) (alpha D) := by
  have e := (rightD p.tr).2 _ (by norm_num) (by norm_num) h
  exact get_leg p.d (by simpa using p.tr) (by simpa [neg_sub] using (rightD p.tr).1)
    (by simpa using (topD p.tr).1) (by linarith only [e]) (by linarith only [top₀ D])

lemma legE : Leg E.swap (top E-1) (1-lef E) (alpha E) :=
  get_leg p.e (by simpa using p.tl) (by simpa using (topE p.tl).1)
    (by simpa using (leftE p.tl).1)
    ((topE p.tl).2 _ (by norm_num) (by norm_num) p.me) (by linarith only [lef₀ E])

lemma bot_lt : bot B < 1 := by
  by_contra! h
  exact p.gap.2.1 (midH (botB p.br).1 p.br (by linarith only [h]) (by norm_num))

lemma axisE (h : E.Contains 0 y) : 1-y < alpha E := p.legE.axis y (by simpa using h)
lemma axisA (h : A.Contains x 0) : 1+x < alpha A := by
  have h' := p.legA.axis (-x) (by simpa using h)
  linarith only [h']

lemma noE : ¬ E.Contains x 0 := miss_middle p.e p.tl p.me (by norm_num)
lemma noA : ¬ A.Contains 0 y := miss_axis p.a p.bl p.ma (by norm_num)
end Outline

lemma Layout.exchange (p : Layout A B D E C F) : Layout A B D E F C := by
  refine ⟨p.toOutline,p.f,p.c,?_⟩
  intro x y hx hx' hy hy'
  have := p.cover x y hx hx' hy hy'
  tauto

namespace Layout
variable (p : Layout A B D E C F)
include p

lemma unique_bottom (hc : hits C) (hf : hits F) : False := by
  obtain ⟨i,hi⟩ := hc
  obtain ⟨j,hj⟩ := hf
  have up (x y : ℝ) (hx : -1 ≤ x) (hx' : x ≤ 1) (hy : 0.415 ≤ y) (hy' : y ≤ 1) :
      D.Contains x y ∨ E.Contains x y := by
    rcases p.cover x y hx hx' (by linarith) hy' with H|H|H|H|H|H
    · linarith only [height p.a p.bl H,hy,rho_lt]
    · linarith only [height p.b p.br H,hy,rho_lt]
    · exact .inl H
    · exact .inr H
    · linarith only [height p.c hi H,hy,rho_lt]
    · linarith only [height p.f hj H,hy,rho_lt]
  have hl := (up (-1) 0.415 (by norm_num) (by norm_num) le_rfl (by norm_num)).resolve_left
    (no_left p.d p.tr)
  have hN : N (alpha E) < 0.415 :=
    p.legE.N.trans_le ((leftE p.tl).2 _ (by norm_num) (by norm_num) hl)
  have hz := p.legE.t0
  unfold N at hN
  rw [div_lt_iff₀ (by positivity : 0 < 1+alpha E)] at hN
  have hz' : alpha E < 0.27 := by linarith only [hN]
  have hd (y : ℝ) (hy : 0.415 ≤ y) (hy' : y ≤ 0.73) : D.Contains 0 y := by
    refine (up _ _ (by norm_num) (by norm_num) hy (by linarith)).resolve_right ?_
    intro H
    linarith only [p.axisE H,hz',hy']
  have hr := (up 1 0.415 (by norm_num) (by norm_num) le_rfl (by norm_num)).resolve_right
    (no_right p.e p.tl)
  have h₁ : D.c+0.58*D.s < 1 := by
    linarith only [(Projection.widths p.d p.tr (hd _ le_rfl (by norm_num))).1,D.hs]
  have h₂ : D.s+0.31*D.c < 1 := by
    linarith only [(Projection.widths p.d (hd _ (by norm_num) le_rfl) hr).2,D.hc]
  have cp : 0 < D.c := by nlinarith only [D.hcs,D.hc,D.hs,h₂]
  have sp : 0 < D.s := by nlinarith only [D.hcs,D.hc,D.hs,h₁]
  have h₃ : 0.58*(1+D.c) < D.s := by
    apply (mul_lt_mul_iff_right₀ sp).mp
    linarith only [D.hcs,mul_lt_mul_of_pos_right h₁ (show 0 < 1+D.c by positivity)]
  have h₄ : 0.31*(1+D.s) < D.c := by
    apply (mul_lt_mul_iff_right₀ cp).mp
    linarith only [D.hcs,mul_lt_mul_of_pos_right h₂ (show 0 < 1+D.s by positivity)]
  linarith only [h₁,h₃,h₄]

lemma toBase (hc : ¬ hits C) : Base A B D E C F := by
  have ha := p.legA.d0
  have hb := p.bot_lt
  have gap (x : ℝ) (hx : bot A-1 < x) (hx' : x < 1-bot B) : F.Contains x (-1) := by
    have l : -1 ≤ x := by linarith only [hx,bot₀ A]
    have r : x ≤ 1 := by linarith only [hx',bot₀ B]
    rcases p.cover x (-1) l r le_rfl (by norm_num) with H|H|H|H|H|H
    · linarith only [hx,(botA p.bl).2 _ l r H]
    · linarith only [hx',(botB p.br).2 _ l r H]
    · exact (no_below p.d p.tr H).elim
    · exact (no_below p.e p.tl H).elim
    · exact (hc ⟨_,H⟩).elim
    · exact H
  have h := limits (closedH F (-1)) (by linarith : bot A-1 < 1-bot B) gap
  exact ⟨p,hc,gap _ (by linarith) (by linarith),h.1,h.2⟩

end Layout
end SixCover.Three
