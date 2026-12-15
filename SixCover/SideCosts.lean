import SixCover.SideFrame

/-! Bounds on intersections with the two positive half-axes. -/
noncomputable section
namespace SixCover.Three.Side
variable {A B D E C F : Square} {x y r d z : ℝ}
namespace Setup
variable (p : Setup A B D E C F)
include p

lemma top_lower : 1-gain E ≤ top D := by
  unfold gain
  linarith only [p.joined,le_max_left (top E-1) 0]

lemma rtD : rt D ≤ gain E := by
  apply rt_hor.trans
  apply mid_bound (show 0 ≤ gain E from le_max_right _ _)
  intro x y _ _ _ X Y
  have P : D.Contains (1-top D) (0+1) := by simpa using (topD p.tr).1
  have R : D.Contains 1 (0+1) := by simpa using p.tr
  linarith only [Chords.horizontal p.d X Y P R,p.top_lower]

lemma rtB : bot B + rt B ≤ 1-4/3*excess B := by
  unfold excess
  by_cases h : B.Contains 1 0
  · have legB : Leg B (rig B-1) (1-bot B) (beta B) :=
      get_leg p.b p.br (rightB p.br).1 (botB p.br).1
        ((rightB p.br).2 _ (by norm_num) (by norm_num) h) (by linarith only [bot₀ B])
    rw [max_eq_left legB.e0]
    have hm : mid B ≤ beta B := mid_bound legB.t0.le
      (fun x _ _ _ hy X _ => by linarith only [legB.axis x X,hy])
    linarith only [legB.cost,hm,rt_hor (Q := B)]
  · have hr : rig B-1 ≤ 0 := by
      by_contra! H
      exact h (midV p.br (rightB p.br).1 (by norm_num) H.le)
    rw [max_eq_right hr]
    have hb : mid B ≤ 1-bot B := by
      apply mid_bound (sub_nonneg.mpr p.small.le)
      intro x y _ _ _ X Y
      have X' : B.Contains x (-1+1) := by simpa using X
      have Y' : B.Contains y (-1+1) := by simpa using Y
      linarith only [Chords.horizontal p.b (botB p.br).1 p.br X' Y']
    linarith only [hb,rt_hor (Q := B)]

lemma upD : up D ≤ excess B := by
  by_cases h : D.Contains 1 0
  · have hv : up D = 0 := Seg.empty (fun _ _ _ => miss_axis_top p.d p.tr h (by norm_num))
    rw [hv]
    exact le_max_right _ _
  have hr : rig D ≤ 1 := by
    by_contra! k
    exact h (midV (rightD p.tr).1 p.tr (by linarith) (by norm_num))
  have hn : 0 ≤ rig B-1 := (rightB p.br).2 0 (by norm_num) (by norm_num)
    (p.mr.resolve_right h)
  have hj : 2 ≤ rig B+rig D := by
    by_contra! k
    obtain ⟨z,hz,hz'⟩ := exists_between (by linarith only [k] : rig B-1 < 1-rig D)
    have hz₀ := hn.trans hz.le
    have hz₁ : z ≤ 1 := by linarith only [hz',rig₀ D]
    have hm : -1 ≤ z := by linarith
    rcases p.cover 1 z (by norm_num) le_rfl hm hz₁ with H|H|H|H|H|H
    · exact no_right p.a p.bl H
    · exact hz.not_ge ((rightB p.br).2 _ hm hz₁ H)
    · exact hz'.not_ge ((rightD p.tr).2 _ hm hz₁ H)
    · exact no_right p.e p.tl H
    · exact no_right p.c p.left.1 H
    · exact p.no_rightF hz₀ H
  unfold excess
  linarith only [hj,up_pair p.d p.tr hr,le_max_left (rig B-1) 0]

lemma upE : 4/3*gain E + up E ≤ 1-lef E := by
  unfold gain
  rcases le_total 1 (top E) with ht|ht
  · have legE : Leg E.swap (top E-1) (1-lef E) (alpha E) :=
      get_leg (Q := E.swap) p.e (by simpa using p.tl) (by simpa using (topE p.tl).1)
        (by simpa using (leftE p.tl).1) (by linarith only [ht]) (by linarith only [lef₀ E])
    have H : E.swap.Contains (1-up E) 0 := by
      simpa [up] using Adj.finish_h (Q := E.swap) (z := 0) legE.mid
    rw [max_eq_left legE.e0]
    linarith only [legE.axis _ H,legE.cost]
  · rw [max_eq_right (by linarith only [ht] : top E-1 ≤ 0)]
    have hu : up E ≤ vert E := by simpa [up,rt,mid,hor,vert,ver,Adj.hor,Adj.ver] using
      (rt_hor (Q := E.swap))
    have hv : vert E ≤ 1-lef E := by
      apply vert_bound (by linarith only [p.gap,p.leg.e0])
      intro x y _ _ _ X Y
      have X' : E.Contains (-1+1) x := by simpa using X
      have Y' : E.Contains (-1+1) y := by simpa using Y
      linarith only [Chords.vertical p.e (leftE p.tl).1 p.tl X' Y']
    linarith only [hu,hv]

lemma upper_length : 1 ≤ excess B + (1-lef E) - 4/3*gain E + up C := by
  linarith only [p.upper,p.upD,p.upE]

lemma right_length : bot B ≤ rt C+gain E+mid F-4/3*excess B := by
  linarith only [p.horizontal,p.rtD,p.rtB,rt_hor (Q := F)]

end Setup
end SixCover.Three.Side
