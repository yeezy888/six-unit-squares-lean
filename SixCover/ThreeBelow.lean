import SixCover.ThreeLayout

/-! The three joined sides force the residual bottom square strictly below the axis. -/
noncomputable section
namespace SixCover.Three
variable {Q A B D E C F : Square} {x y r z h T : ℝ}

structure Joined (A B D E C F : Square) : Prop extends Base A B D E C F where
  joinL : 2 ≤ lef A+lef E
  joinT : 2 ≤ top D+top E
  joinR : 2 ≤ rig B+rig D

def localTR (Q : Square) : Square :=
  ⟨Q.c,Q.s,Q.c+Q.s-Q.a-Q.w,Q.c-Q.s-Q.b-Q.w,Q.w,Q.hc,Q.hs,Q.hcs,Q.hw⟩

@[simp] lemma localTR_mem {v u : ℝ} :
    (localTR Q).Contains v u ↔ Q.Contains (1-v) (1-u) := by
  simp only [localTR,Square.Contains,Inside]
  constructor <;> rintro ⟨i,j,k,l⟩ <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith

lemma mid_bound {b : ℝ} (hb : 0 ≤ b)
    (H : ∀ x y, -1 ≤ x → x ≤ y → y ≤ 1 → Q.Contains x 0 → Q.Contains y 0 → y-x ≤ b) :
    mid Q ≤ b := by
  by_cases h : ∃ x : ℝ, -1 ≤ x ∧ x ≤ 1 ∧ Q.Contains x 0
  · obtain ⟨x,y,hx,hxy,hy,X,Y,eq,_⟩ := Seg.ends (closedH Q 0) h
    unfold mid hor
    exact eq.trans_le (H x y hx hxy hy X Y)
  · push Not at h
    exact (Seg.empty h).trans_le hb

lemma mid_zero (h : ∀ x, -1 ≤ x → x ≤ 1 → ¬ Q.Contains x 0) : mid Q = 0 := Seg.empty h

lemma vert_bound {b : ℝ} (hb : 0 ≤ b)
    (H : ∀ x y, -1 ≤ x → x ≤ y → y ≤ 1 → Q.Contains 0 x → Q.Contains 0 y → y-x ≤ b) :
    vert Q ≤ b := by
  by_cases h : ∃ x : ℝ, -1 ≤ x ∧ x ≤ 1 ∧ Q.Contains 0 x
  · obtain ⟨x,y,hx,hxy,hy,X,Y,eq,_⟩ := Seg.ends (closedV Q 0) h
    unfold vert ver
    exact eq.trans_le (H x y hx hxy hy X Y)
  · push Not at h
    exact (Seg.empty h).trans_le hb

lemma Outline.midA (p : Outline A B D E) : mid A ≤ alpha A :=
  mid_bound p.legA.t0.le (fun _ _ hx _ _ _ Y => by linarith only [p.axisA Y,hx])

lemma Outline.midB (p : Outline A B D E) (h : B.Contains 1 0) : mid B ≤ beta B :=
  mid_bound (p.legB h).t0.le (fun _ _ _ _ hy X _ => by linarith only [(p.legB h).axis _ X,hy])

lemma Outline.midD (p : Outline A B D E) (h : D.Contains 1 0) : mid D ≤ alpha D := by
  apply mid_bound (p.legD h).t0.le
  intro x y _ _ hy X _
  have H : D.flipY.Contains x 0 := by simpa using X
  linarith only [(p.legD h).axis _ H,hy]

lemma Outline.midD' (p : Outline A B D E) (ht : 0 ≤ T) (h : 1-T ≤ top D) : mid D ≤ T := by
  apply mid_bound ht
  intro x y _ _ _ X Y
  have P : D.Contains (1-top D) (0+1) := by simpa using (topD p.tr).1
  have R : D.Contains 1 (0+1) := by simpa using p.tr
  linarith only [Chords.horizontal p.d X Y P R,h]

lemma Outline.costB (p : Outline A B D E) : bot B+mid B ≤ 1-4/3*max (rig B-1) 0 := by
  by_cases h : B.Contains 1 0
  · rw [max_eq_left (p.legB h).e0]
    linarith only [(p.legB h).cost,p.midB h]
  · have hr : rig B-1 ≤ 0 := by
      by_contra! H
      exact h (midV p.br (rightB p.br).1 (by norm_num) H.le)
    rw [max_eq_right hr]
    have hb : mid B ≤ 1-bot B := by
      apply mid_bound (sub_nonneg.mpr p.bot_lt.le)
      intro x y _ _ _ X Y
      have X' : B.Contains x (-1+1) := by simpa using X
      have Y' : B.Contains y (-1+1) := by simpa using Y
      linarith only [Chords.horizontal p.b (botB p.br).1 p.br X' Y']
    linarith only [hb]

lemma Layout.cover_mid (p : Layout A B D E C F) :
    2 ≤ mid A+mid B+mid D+mid C+mid F := by
  have cov (x : ℝ) (hx : -1 ≤ x) (hx' : x ≤ 1) :
      A.Contains x 0 ∨ B.Contains x 0 ∨ D.Contains x 0 ∨ C.Contains x 0 ∨ F.Contains x 0 := by
    rcases p.cover x 0 hx hx' (by norm_num) (by norm_num) with H|H|H|H|H|H
    · exact .inl H
    · exact .inr (.inl H)
    · exact .inr (.inr (.inl H))
    · exact (p.noE H).elim
    · exact .inr (.inr (.inr (.inl H)))
    · exact .inr (.inr (.inr (.inr H)))
  have h := Seg.cover5 (closedH A 0) (closedH B 0) (closedH D 0) (closedH C 0) (closedH F 0) cov
  unfold mid hor
  linarith only [h]

lemma Base.midF (p : Base A B D E C F) (H : ∃ x, F.Contains x 0) :
    2-bot A-bot B+mid F < 1 := by
  obtain ⟨x,hx⟩ := H
  have h : x^2 < 1 := by linarith only [distance p.f hx p.bottom]
  obtain ⟨l,r,_,_,_,L,R,eq,_⟩ := Seg.ends (closedH F 0)
    ⟨x,(by nlinarith : -1 ≤ x),(by nlinarith : x ≤ 1),hx⟩
  have L' : F.Contains l (-1+1) := by simpa using L
  have R' : F.Contains r (-1+1) := by simpa using R
  unfold mid hor
  linarith only [eq,Chords.horizontal p.f p.endA p.endB L' R']

lemma Base.below_of_miss (p : Base A B D E C F) (H : ¬ ∃ x, F.Contains x 0) : low F := by
  intro x y k
  by_contra! hn
  let u := 1/(1+y)
  have hu : 0 ≤ u := by unfold u; positivity
  have hu' : u ≤ 1 := (div_le_one (by positivity : 0 < 1+y)).mpr (by linarith)
  have id : u*(1+y) = 1 := div_mul_cancel₀ _ (by positivity)
  apply H
  refine ⟨u*x,?_⟩
  have b := p.bottom
  unfold Square.Contains Inside at b k ⊢
  have hv := sub_nonneg.mpr hu'
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left b.1 hv,mul_le_mul_of_nonneg_left k.1 hu,
      congrArg (fun v : ℝ => F.s*v) id],
    by linarith only [mul_le_mul_of_nonneg_left b.2.1 hv,mul_le_mul_of_nonneg_left k.2.1 hu,
      congrArg (fun v : ℝ => F.s*v) id],
    by linarith only [mul_le_mul_of_nonneg_left b.2.2.1 hv,mul_le_mul_of_nonneg_left k.2.2.1 hu,
      congrArg (fun v : ℝ => F.c*v) id],
    by linarith only [mul_le_mul_of_nonneg_left b.2.2.2 hv,mul_le_mul_of_nonneg_left k.2.2.2 hu,
      congrArg (fun v : ℝ => F.c*v) id]⟩

lemma Base.left_data (p : Base A B D E C F) (hl : 2 ≤ lef A+lef E) :
    N (alpha E) < lef A-1 ∧ alpha E < 21/80 ∧ top E-1 < 3/20 ∧
    10/7*alpha E < 4/3*(lef A-1)-(top E-1) := by
  have hN : N (alpha E) < lef A-1 := by linarith only [p.legE.N,hl]
  have hz := p.legE.t0
  obtain ⟨hz',hd⟩ := Angle.left_join hz (hN.trans p.legA.rho) p.legE.delta
  refine ⟨hN,hz',hd,?_⟩
  have hlo : 30/19*alpha E < N (alpha E) := by
    unfold N
    rw [lt_div_iff₀ (by positivity : 0 < 1+alpha E)]
    linarith only [mul_lt_mul_of_pos_right hz' hz,hz]
  have hhi : delta (alpha E) < 0.58*alpha E := by
    unfold delta
    rw [div_lt_iff₀ (by nlinarith : 0 < 1-alpha E^2)]
    linarith only [mul_pos hz (show 0 < 0.58*(1-alpha E^2)-2*alpha E by nlinarith)]
  linarith only [hlo,hhi,hN,p.legE.delta,hz]

namespace Joined
variable (p : Joined A B D E C F)
include p

lemma axis (H : D.Contains 0 (1-alpha E)) :
    B.Contains 1 0 ∧ alpha E < beta D ∧ beta D < 2/5 ∧
      15/14*beta D < rig B-1 ∧ ¬ D.Contains 0 (1-beta D) := by
  have hm : B.Contains 1 0 := p.mr.resolve_right (fun h =>
    miss_axis_top p.d p.tr h (by norm_num) H)
  have hN := (p.left_data p.joinL).1.trans p.legA.rho
  have o : (localTR D).Contains 0 0 := by simpa using p.tr
  have L : (localTR D).Contains (top D) 0 := by simpa using (topD p.tr).1
  have T : (localTR D).Contains 0 (rig D) := by simpa using (rightD p.tr).1
  have P : (localTR D).Contains 1 (alpha E) := by simpa using H
  obtain ⟨h₁,h₂,h₃,h₄,ha,_⟩ := Angle.upper_angle (localTR D).hc (localTR D).hs (localTR D).hcs
    (show (localTR D).w < 1 from p.d) p.legE.t0 hN p.legE.delta (p.legB hm).rho
    (show 1-(top E-1) ≤ top D by linarith only [p.joinT])
    (show 1-(rig B-1) ≤ rig D by linarith only [p.joinR]) (show beta D = D.s/(1+D.c) by rfl) o L T P
  refine ⟨hm,h₁,h₂,by linarith only [h₃,h₄],?_⟩
  intro H'
  exact (lt_irrefl _) (ha (beta D) (show (localTR D).Contains 1 (beta D) by simpa using H'))

lemma high (hz : alpha E ≤ h) (hh : h < 2/5) (H : ¬ D.Contains 0 (1-h)) :
    C.Contains 0 (1-h) := by
  have h₀ := p.legE.t0.trans_le hz
  rcases p.cover 0 (1-h) (by norm_num) (by norm_num) (by linarith) (by linarith)
    with k|k|k|k|k|k
  · exact (p.noA k).elim
  · linarith only [height p.b p.br k,hh,rho_lt]
  · exact (H k).elim
  · linarith only [p.axisE k,hz]
  · exact k
  · linarith only [height p.f p.bottom k,hh,rho_lt]

lemma below : low F := by
  apply p.below_of_miss
  intro H
  have bound : 1+10/7*alpha E+4/3*max (rig B-1) 0 < mid C := by
    linarith only [p.cover_mid,p.midF H,p.legA.cost,p.midA,p.costB,
      p.midD' p.legE.e0 (by linarith only [p.joinT]),(p.left_data p.joinL).2.2.2]
  obtain ⟨h,h₀,h₁,h₂,h₃⟩ : ∃ h : ℝ, 0 < h ∧ h < 2/5 ∧ 1+10/7*h < mid C ∧ C.Contains 0 (1-h) := by
    by_cases k : D.Contains 0 (1-alpha E)
    · obtain ⟨_,hz,hh,he,H'⟩ := p.axis k
      exact ⟨beta D,p.legE.t0.trans hz,hh,
        by linarith only [bound,he,p.legE.t0,le_max_left (rig B-1) 0],p.high hz.le hh H'⟩
    · have hz : alpha E < 2/5 := by linarith only [(p.left_data p.joinL).2.1]
      exact ⟨alpha E,p.legE.t0,hz,by linarith only [bound,le_max_right (rig B-1) 0],
        p.high le_rfl hz k⟩
  have hn : ∃ x : ℝ, -1 ≤ x ∧ x ≤ 1 ∧ C.Contains x 0 := by
    by_contra! H'
    linarith only [h₂,h₀,mid_zero H']
  obtain ⟨x,y,_,_,_,X,Y,eq,_⟩ := Seg.ends (closedH C 0) hn
  change mid C = y-x at eq
  have h₄ : y-x < 1.415 := by
    nlinarith only [distance p.c Y X,sq_nonneg (y-x-1.415)]
  have h₅ : h < 0.3 := by linarith only [h₄,eq,h₂]
  have ht := Chords.triangle p.c X Y h₃
  have h₆ : (y-x)*(1-h) < 1 := by
    simp only [sub_zero,sub_self,mul_zero] at ht
    linarith only [ht,le_abs_self ((y-x)*(1-h))]
  linarith only [h₆,mul_lt_mul_of_pos_right (show 1+10/7*h < y-x by linarith only [eq,h₂])
    (show 0 < 1-h by linarith),mul_lt_mul_of_pos_left h₅ h₀]

lemma center : C.Contains 0 0 := by
  rcases p.cover 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) with k|k|k|k|k|k
  · exact (p.noA k).elim
  · exact (off_right p.b p.br (by norm_num) le_rfl k).elim
  · exact (off_right p.d p.tr (by norm_num) le_rfl k).elim
  · exact (p.noE k).elim
  · exact k
  · exact (lt_irrefl _ (p.below _ _ k)).elim
end Joined
end SixCover.Three
