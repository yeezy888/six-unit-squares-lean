import SixCover.ThreeCost

/-! A residual square containing the bottom midpoint cannot also cover
the centre. Both possible incidences at the centre are considered. -/
noncomputable section
namespace SixCover.Three
variable {Q A B D E C F : Square} {x y r d z h T : ℝ}

lemma parallel_le (hw : Q.w < 1) (hL : 0 < lef Q) (hU : 0 < up Q) :
    lef Q + up Q < 1 := by
  have k : ∃ x : ℝ, -1 ≤ x ∧ x ≤ 1 ∧ Q.Contains (-1) x := by
    by_contra! hn
    exact hL.ne' (Seg.empty hn)
  obtain ⟨l,r,_,_,_,L,R,eq,_⟩ := Seg.ends (closedV Q (-1)) k
  have hu : 0 < Adj.hor Q.swap 0 := by simpa [up] using hU
  obtain ⟨a,b,_,_,_,A,B,E⟩ := Adj.h_endpoints hu
  have A' : Q.Contains (-1+1) a := by simpa using A
  have B' : Q.Contains (-1+1) b := by simpa using B
  have he : up Q = b-a := by simpa [up] using E
  change lef Q = r-l at eq
  linarith only [Chords.vertical hw L R A' B',eq,he]

lemma parallel_total (hw : Q.w < 1) (hc : Q.Contains 0 0) : lef Q + rig Q + up Q ≤ 1 := by
  have bound {u : ℝ} (hu : u^2=1) :
      ver Q u + up Q ≤ 1 := by
    by_cases h : ∃ y : ℝ, -1 ≤ y ∧ y ≤ 1 ∧ Q.Contains u y
    · obtain ⟨l,r,_,_,_,L,R,eq,_⟩ := Seg.ends (closedV Q u) h
      change ver Q u = r-l at eq
      rcases (sq_eq_one_iff.mp hu) with h|h
      · subst u
        have L' : Q.Contains (0+1) l := by simpa using L
        have R' : Q.Contains (0+1) r := by simpa using R
        linarith only [eq,Chords.vertical hw hc (up_pt hc) L' R']
      · subst u
        have H : Q.Contains (-1+1) 0 := by simpa using hc
        have U : Q.Contains (-1+1) (up Q) := by simpa using up_pt hc
        linarith only [eq,Chords.vertical hw L R H U]
    · push Not at h
      have he : ver Q u = 0 := Seg.empty h
      linarith only [he,up₁ Q]
  by_cases h : ∃ y, Q.Contains (-1) y
  · obtain ⟨y,Y⟩ := h
    have hr : rig Q = 0 := Seg.empty (fun _ _ _ => no_right hw Y)
    rw [hr,add_zero]
    exact bound (by norm_num)
  · have hl : lef Q = 0 := Seg.empty (fun y _ _ H => h ⟨y,H⟩)
    rw [hl,zero_add]
    exact bound (by norm_num)

lemma top_contact (hw : Q.w < 1) (hc : Q.Contains 0 0)
    (h : ∃ x, -1 ≤ x ∧ x ≤ 1 ∧ Q.Contains x 1) :
    lt Q+rt Q+top Q < 1 := by
  obtain ⟨l,r,_,_,_,L,R,eq,_⟩ := Seg.ends (closedH Q 1) h
  have L' : Q.Contains l (0+1) := by simpa using L
  have R' : Q.Contains r (0+1) := by simpa using R
  change top Q = r-l at eq
  linarith only [eq,Chords.horizontal hw (lt_pt hc) (rt_pt hc) L' R']

private lemma side_ineq {c s X Y Z a b : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hid : c^2+s^2=1) (hx : 0 ≤ X) (hy : Y ≤ 1)
    (h₁ : c*(1+X)+s*b < 1) (h₂ : c*Z+s*Y < 1)
    (h₃ : s*(1-Y) ≤ c*a) (h₄ : s*(X+Y) < 1) :
    X+Y+Z+(b-a) < 2 := by
  have hc' : c ≤ 1 := by nlinarith
  have hs' : s ≤ 1 := by nlinarith
  have est : c*s*(X+Y+Z+(b-a)-2) < c*(s-c)*X+c*s*Y+c+s-1-2*s*c := by
    linarith only [mul_lt_mul_of_pos_left h₁ hc,mul_lt_mul_of_pos_left h₂ hs,
      mul_le_mul_of_nonneg_left h₃ hs.le,hid]
  apply sub_neg.mp
  apply neg_of_mul_neg_right _ (mul_pos hc hs).le
  apply est.trans_le
  rcases le_total s c with H|H
  · linarith only [mul_nonneg (mul_nonneg hc.le (sub_nonneg.mpr H)) hx,
      mul_le_mul_of_nonneg_left hy (mul_pos hc hs).le,
      mul_nonneg (sub_nonneg.mpr hc') (sub_nonneg.mpr hs')]
  · apply le_of_mul_le_mul_left _ hs
    have h₅ := mul_le_mul_of_nonneg_left h₄.le (mul_nonneg hc.le (sub_nonneg.mpr H))
    have h₆ := mul_le_mul_of_nonneg_left hy (mul_nonneg (sq_nonneg c) hs.le)
    have h₇ := mul_nonneg (sub_nonneg.mpr hs')
      (add_nonneg (sq_nonneg (s-c)) (mul_nonneg hs.le (sub_nonneg.mpr hs')))
    linarith only [h₅,h₆,h₇,hid,congrArg (fun v : ℝ => v*s) hid]

lemma side_contact (hw : Q.w < 1) (hc : Q.Contains 0 0) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hp : Q.Contains 1 y) : lt Q+rt Q+up Q+rig Q < 2 := by
  obtain ⟨a,b,_,_,_,A,B,eq,hm⟩ := Seg.ends (closedV Q 1)
    ⟨y,(by linarith : -1 ≤ y),hy',hp⟩
  change rig Q = b-a at eq
  have hb := hy.trans (hm y (by linarith) hy' hp).2
  have L := lt_pt hc
  have R := rt_pt hc
  have U := up_pt hc
  rw [eq]
  rcases le_total a 0 with h|h
  · have M := midV A B h hb
    have v := Axial.axial (C:=Q.flipX) (a:=b) (b:=-a) (r:=lt Q) (u:=up Q) (v:=0)
      hw hb (by linarith) (lt₀ Q) (by simpa using M) (by simpa using B) (by simpa using A)
      (by simpa using L) (by simpa using U) (by simpa using hc)
    linarith only [v.2.1,rt₁ Q]
  · have cp : 0 < Q.c := by
      by_contra! H
      have h₀ := le_antisymm H Q.hc
      have hs : Q.s = 1 := by nlinarith only [Q.hcs,h₀,Q.hs]
      have hp := (Projection.widths hw hc A).2
      rw [h₀,hs] at hp
      linarith
    have sp : 0 < Q.s := by
      by_contra! H
      have h₀ := le_antisymm H Q.hs
      have hs : Q.c = 1 := by nlinarith only [Q.hcs,h₀,Q.hc]
      have hp := (Projection.widths hw A hc).1
      rw [h₀,hs] at hp
      linarith
    have reach : Q.s*(1-rt Q) ≤ Q.c*a := by
      by_contra! hn
      let t := 1-Q.c*a/Q.s
      have ht : rt Q < t := by
        have hk := (div_lt_iff₀ sp).mpr (by linarith only [hn] : Q.c*a < (1-rt Q)*Q.s)
        unfold t
        linarith only [hk]
      have ht₀ := (rt₀ Q).trans ht.le
      have ht₁ : t ≤ 1 := by
        unfold t
        exact sub_le_self _ (by positivity)
      have he : -Q.s*t = -Q.s+Q.c*a := by
        unfold t
        field_simp
        ring
      apply ht.not_ge
      apply rt_max hc ht₀ ht₁
      exact ⟨by linarith only [hc.1,mul_nonneg cp.le ht₀],
        by linarith only [A.2.1,mul_le_mul_of_nonneg_left ht₁ cp.le,mul_nonneg sp.le h],
        by linarith only [A.2.2.1,he],by linarith only [A.2.2.2,he]⟩
    exact side_ineq cp sp Q.hcs (lt₀ Q) (rt₁ Q)
      (by linarith only [(Projection.widths hw B L).1])
      (by linarith only [(Projection.widths hw U R).2])
      reach (by linarith only [(Projection.widths hw L R).2])

namespace Shared
variable (p : Shared A B D E C F)
include p

lemma off (hc : ¬ C.Contains 0 0) : False := by
  have nr (y : ℝ) : ¬ C.Contains 1 y :=
    fun H => hc (no_axis_right p.c (sub_nonneg.mpr p.legA.t1.le) p.left H)
  have nh (x : ℝ) (hx : 0 ≤ x) : ¬ C.Contains x 0 :=
    fun H => hc (midH p.left H (by linarith only [p.legA.t1]) hx)
  have h₁ : rt C = 0 := Seg.empty (fun x hx _ => nh x hx)
  have h₂ : rig C = 0 := Seg.empty (fun y _ _ => nr y)
  have h₃ : 1-bot A+up F+up D < 1-top D := by
    linarith only [h₁,h₂,p.gridB,p.gridD,p.right_cost,p.right_side,p.charge]
  have hT : 2 ≤ top D+top E := by
    by_contra! H
    have hd := distance p.c (p.top_ends H).2 p.left
    have hi : 1 < 1-top D- -(1-alpha A) := by
      linarith only [h₃,p.legA.cost,p.legA.e0,up₀ D,up₀ F]
    nlinarith only [hd,hi,sq_nonneg (1-top D- -(1-alpha A)-1)]
  have h₄ : 1 < lef C+up C := by
    linarith only [hT,p.legE.cost',p.upE,p.upper_cost,p.left_side,p.legA.cost,p.legA.t0,
      p.legA.e0,h₃]
  have hL : 0 < lef C := by linarith only [h₄,up₁ C]
  have hU : 0 < up C := by
    linarith only [hT,p.legE.cost',p.upE,p.upper_cost,h₃,p.legA.d0,p.legE.d1]
  linarith only [h₄,parallel_le p.c hL hU]

lemma cost (hc : C.Contains 0 0) : 2 < lt C+rt C+up C+top C+lef C+rig C := by
  have hL : 1-alpha A ≤ lt C := by
    apply rt_max (Q:=C.flipX) (by simpa using hc) (by linarith only [p.legA.t1])
      (by linarith only [p.legA.t0])
    simpa using p.left
  linarith only [p.charge,p.gridB,p.gridD,p.upper_cost,p.right_cost,p.right_side,
    p.left_side,p.top_side,p.legA.cost,p.legA.e0,p.legE.cost',p.upE,hL]

lemma shared (hc : C.Contains 0 0) : False := by
  have cost := p.cost hc
  have hT : ¬ ∃ x : ℝ, -1 ≤ x ∧ x ≤ 1 ∧ C.Contains x 1 := by
    intro h
    linarith only [cost,top_contact p.c hc h,parallel_total p.c hc]
  push Not at hT
  have ht : top C = 0 := Seg.empty hT
  have htr : 2 ≤ top D+top E := by linarith only [p.top_side,ht]
  have noR (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 1) : ¬ C.Contains 1 y := by
    intro k
    have hl : lef C = 0 := Seg.empty (fun _ _ _ => no_left p.c k)
    linarith only [cost,ht,hl,side_contact p.c hc hy hy' k]
  have noL (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 1) : ¬ C.Contains (-1) y := by
    intro k
    have hr : rig C = 0 := Seg.empty (fun _ _ _ => no_right p.c k)
    have h := side_contact (Q:=C.flipX) p.c (by simpa using hc) hy hy' (by simpa using k)
    have h₁ : lt C.flipX = rt C := by simp [lt,rt,Adj.hor]
    have h₂ : rt C.flipX = lt C := rfl
    have h₃ : up C.flipX = up C := by simp [up,Adj.ver]
    have h₄ : rig C.flipX = lef C := by
      have K : C.flipX.Contains 1 = C.Contains (-1) := funext (fun y => propext (C.flipX_mem 1 y))
      simp only [rig,lef,ver,K]
    linarith only [cost,ht,hr,h,h₁,h₂,h₃,h₄]
  have hl : 2 ≤ lef A + lef E := by
    by_contra! H
    exact noL _ p.legA.e0 (by linarith only [p.legA.rho,rho_lt]) (p.left_ends H).1
  have hr : 2 ≤ rig B + rig D := by
    by_contra! H
    have right (y : ℝ) (hy : rig B-1 < y) (hy' : y < 1-rig D) : C.Contains 1 y := by
      have h₁ : -1 ≤ y := by linarith only [hy,rig₀ B]
      have h₂ : y ≤ 1 := by linarith only [hy',rig₀ D]
      rcases p.cover 1 y (by norm_num) le_rfl h₁ h₂ with k|k|k|k|k|k
      · exact (no_right p.a p.bl k).elim
      · linarith only [hy,(rightB p.br).2 _ h₁ h₂ k]
      · linarith only [hy',(rightD p.tr).2 _ h₁ h₂ k]
      · exact (no_right p.e p.tl k).elim
      · exact k
      · exact (p.noFR k).elim
    have k := (limits (closedV C 1) (by linarith : rig B-1 < 1-rig D) right).2
    have hR : 1-rig D < 0 := lt_of_not_ge (fun hn =>
      noR _ hn (by linarith only [rig₀ D]) k)
    have hD := midV (rightD p.tr).1 p.tr hR.le (by norm_num)
    have hu : C.Contains 0 (1-alpha E) := by
      have hz := (p.left_data hl).2.1
      rcases p.cover 0 (1-alpha E) (by norm_num) (by norm_num)
        (by linarith) (by linarith only [p.legE.t0]) with k|k|k|k|k|k
      · exact (p.noA k).elim
      · linarith only [height p.b p.br k,hz,rho_lt]
      · exact (miss_axis_top p.d p.tr hD (by norm_num) k).elim
      · linarith only [p.axisE k]
      · exact k
      · linarith only [height p.f p.bottom k,hz,rho_lt]
    have hg := left_three_points (C:=C.flipX) (t:=rig D-1) (r:=1-alpha A) (u:=1-alpha E)
      p.c (by linarith) (by linarith only [p.legA.t1]) (by simpa [neg_sub] using k)
      (by simpa using p.left) (by simpa using hu)
    linarith only [hg,hl,p.legA.cost',p.legA.d1,p.legE.cost',p.legE.e0]
  have j : Joined A B D E C F := ⟨p.toBase,hl,htr,hr⟩
  exact (lt_irrefl _) (j.below 0 0 p.fo)
end Shared

theorem center_exclusion (p : Base A B D E C F) (h : F.Contains 0 0) : False := by
  have hs : Shared A B D E C F := ⟨p,h⟩
  by_cases hc : C.Contains 0 0
  · exact hs.shared hc
  · exact hs.off hc

end SixCover.Three
