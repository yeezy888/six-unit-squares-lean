import SixCover.Reindex
import SixCover.ThreeAxis

/-! Section 8 from incidences and the three joined sides. -/
noncomputable section
namespace SixCover.Three
variable {Q A B D E C F : Square} {x y r d z h T : ℝ}

lemma beta_lt (hw : Q.w < 1) (ho : Q.Contains 1 1) (hp : Q.Contains 0 y) : beta Q < 1 := by
  have hc : 0 < Q.c := by
    by_contra! h
    have h₀ := le_antisymm h Q.hc
    have H : Q.s = 1 := by nlinarith only [Q.hcs,Q.hs,h₀]
    have k := (Projection.widths hw hp ho).2
    rw [h₀,H] at k
    linarith
  unfold beta
  rw [div_lt_iff₀ (by positivity : 0 < 1+Q.c)]
  nlinarith only [hc,Q.hcs,sq_nonneg Q.c]

namespace Joined
variable (p : Joined A B D E C F)
include p

lemma lower_case {P : Family} (f : Reframing P (pack A B D E C F))
    (H : D.Contains 0 (1-alpha E)) : Oriented P := by
  have h := (p.axis H).1
  have l := p.legB h
  let w : Wedge C (beta B) (beta D) (top E-1) :=
    ⟨A,B,D,E,F,top D,p.a,p.b,p.d,p.e,p.f,p.c,p.bl,p.tl,p.br,p.tr,(topD p.tr).1,
      by linarith only [p.joinT],rfl,rfl,l.t1,beta_lt p.d p.tr H,p.below,by
        intro x y hx hx' hy hy'
        have := p.cover x y hx hx' hy hy'
        tauto⟩
  obtain ⟨d,hd⟩ := p.down p.center
  have hl := (p.left_data p.joinL).1
  have hleg : bot A < g (alpha A)-lam (alpha A)*N (alpha E) := by
    linarith only [p.legA.upper,mul_lt_mul_of_pos_left hl (Change.lam_pos p.legA.t0 p.legA.t1)]
  let b := 2-bot A-bot B
  let bdata : BaseData F b d 0 :=
    ⟨bot A-1,1-bot B,1-d,p.endA,p.endB,by simpa using p.down_first hd h,
      by unfold b; ring,by unfold b; linarith only [p.legA.d0,p.bot_lt],by linarith⟩
  refine .inr ⟨C,alpha A,alpha E,beta D,beta B,top E-1,d,bot A,bot B,b,
    ⟨w,p.legA.t0,p.legA.t1,p.legE.t0,l.t0,rig B-1,rig D,
      by linarith only [p.joinR],(rightD p.tr).1,H,p.legE.e0,p.legE.delta,
      lt_min (hl.trans p.legA.rho) (hl.trans p.legA.delta),l.cap,hleg,
      by linarith only [l.upper],rfl,rfl,p.me,hd.2.2.1,by unfold b; linarith,bdata⟩,?_⟩
  exact f

lemma lower_chord (hd : DownEnd C d) :
    ∃ y, F.Contains 0 y ∧ -d-SixCover.E (alpha E) ≤ y := by
  have hz := p.legE.t0
  have hz' := (p.left_data p.joinL).2.1
  have hk : 0 < K (alpha E) := div_pos (by positivity) (by nlinarith)
  have hk' : K (alpha E) < 1 := by
    unfold K
    rw [div_lt_iff₀ (by nlinarith : 0 < 1-2*alpha E^2)]
    nlinarith
  have hE : 0 ≤ SixCover.E (alpha E) := div_nonneg (by positivity) (by nlinarith)
  by_cases h : B.Contains 1 0
  · exact ⟨-d,p.down_first hd h,by linarith⟩
  have u := p.legD (p.mr.resolve_left h)
  have hd₃ : 1-top D < delta (alpha E) := by linarith only [p.joinT,p.legE.delta]
  have ht₃ : alpha D < K (alpha E) := by
    obtain ⟨h₁,h₂⟩ := First.q_delta hz hz'
    rw [← h₂]
    exact u.tq.trans (First.q_increasing hd₃ (by linarith only [h₁]))
  have he₃ : rig D-1 < SixCover.E (alpha E) := by
    have ht := u.delta.trans_le (dmono u.t0.le ht₃.le hk')
    unfold delta at ht
    exact ht
  obtain ⟨hf,hf',hfmax⟩ := Seg.start (closedV F 0)
    (by linarith only [hd.2.1] : -1 ≤ -d) p.bottom
  refine ⟨_,hf',?_⟩
  by_contra! H
  have hlt : -1+Seg.len (F.Contains 0) (-1) (-d) < -d := by linarith
  have cov (y : ℝ) (hy : -1+Seg.len (F.Contains 0) (-1) (-d) < y) (hy' : y < -d) :
      B.Contains 0 y := by
    have hl : -1 ≤ y := by linarith only [hy,Seg.nonneg (F.Contains 0) (-1) (-d)]
    exact (p.down_cover hd hl hy').resolve_right (fun k => hy.not_ge (hfmax _ hl hy'.le k))
  obtain ⟨k,k'⟩ := limits (closedV B 0) hlt cov
  have L : B.Contains (0+1) (-1) := by simpa using p.br
  have R : B.Contains (0+1) (rig B-1) := by simpa using (rightB p.br).1
  linarith only [Chords.vertical p.b k k' L R,H,he₃,p.joinR]

lemma upper_case {P : Family} (f : Reframing P (pack A B D E C F))
    (H : C.Contains 0 (1-alpha E)) : Oriented P := by
  let w : Wedge C.flipX (alpha A) (alpha E) 0 :=
    ⟨B.flipX,A.flipX,E.flipX,D.flipX,F.flipX,1,p.b,p.a,p.e,p.d,p.f,p.c,
      by simpa using p.br,by simpa using p.tr,by simpa using p.bl,by simpa using p.tl,
      by simpa using p.me,by norm_num,rfl,rfl,p.legA.t1,p.legE.t1,by
        intro x y h
        exact p.below (-x) y (by simpa using h),by
        intro x y hx hx' hy hy'
        simp only [Square.flipX_mem]
        have := p.cover (-x) y (by linarith) (by linarith) hy hy'
        tauto⟩
  obtain ⟨d,hd⟩ := p.down p.center
  obtain ⟨r,hr⟩ := p.rightEnd (fun k => (lt_irrefl _) (p.below _ _ k))
  obtain ⟨l,hl,_,L⟩ := p.leftEnd p.below
  obtain ⟨hn,hz,_,_⟩ := p.left_data p.joinL
  have hl' : 2*alpha E < l := by
    have h := p.legE.t0
    have hin : 3/2*alpha E < N (alpha E) := by
      unfold N
      rw [lt_div_iff₀ (by positivity : 0 < 1+alpha E)]
      linarith only [mul_lt_mul_of_pos_right hz h,h]
    linarith only [hin,hn,p.legA.cost,p.legA.d1,hl]
  have hleg : bot A < 1-SixCover.D (alpha A) (alpha E) := by
    unfold SixCover.D
    linarith only [p.legA.lower,mul_lt_mul_of_pos_left hn (Change.lam_pos p.legA.t0 p.legA.t1)]
  obtain ⟨y,hf,hy⟩ := p.lower_chord hd
  let b := 2-bot A-bot B
  let bdata : BaseData F.flipX b d (SixCover.E (alpha E)) :=
    ⟨bot B-1,1-bot A,1+y,by simpa [neg_sub] using p.endB,by simpa [neg_sub] using p.endA,
      by simpa using hf,by unfold b; ring,
      by unfold b; linarith only [p.legA.d0,p.bot_lt],by linarith only [hy]⟩
  refine .inl ⟨C.flipX,alpha A,alpha E,l,r,1-alpha E,d,top E-1,bot A,bot B,b,SixCover.E (alpha E),
    ⟨w,p.legA.t0,p.legE.t0,hz,hn.trans p.legA.cap,p.legE.e0,p.legE.delta,hl,hl',
      hr.1,hr.2.1,le_rfl,by simpa using hr.2.2.1,by simpa using L,by simpa using H,
      by simpa using hd.2.2.1,hleg,p.right_endpoints p.below hr (by linarith only [p.joinT]),
      by unfold b; linarith,le_rfl,bdata⟩,?_⟩
  exact f.flipX

theorem oriented {P : Family} (f : Reframing P (pack A B D E C F)) : Oriented P := by
  by_cases H : D.Contains 0 (1-alpha E)
  · exact p.lower_case f H
  · exact p.upper_case f (p.high le_rfl (by linarith only [(p.left_data p.joinL).2.1]) H)

theorem impossible : False :=
  no_oriented _ (p.oriented (P:=pack A B D E C F)
    ⟨Equiv.refl _,false,1,1,by norm_num,by norm_num,by intros; simp⟩)

end Joined
end SixCover.Three
