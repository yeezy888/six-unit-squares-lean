import SixCover.Scaling
import SixCover.Corner

/-! Section 1. Projection inequalities for chords and triangles, and scalar
    consequences for the perimeter of a unit cell and the six grid lines. -/
noncomputable section
namespace SixCover.Chords

private theorem pair {c s p q : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) (hcs : c^2+s^2 = 1)
    (hp : c+s*p < 1) (hq : s+c*q < 1) : p+q < 1 := by
  have cp : 0 < c := by
    by_contra! h
    have he : c = 0 := by linarith
    rw [he] at hcs hq
    nlinarith
  have sp : 0 < s := by
    by_contra! h
    have he : s = 0 := by linarith
    rw [he] at hcs hp
    nlinarith
  have h₀ : 0 ≤ (1-c)*(1-s) := mul_nonneg (by nlinarith) (by nlinarith)
  apply (mul_lt_mul_iff_right₀ (mul_pos cp sp)).mp
  linarith only [hcs, h₀, mul_lt_mul_of_pos_left hp cp, mul_lt_mul_of_pos_left hq sp]

variable {Q : Square} {x y a b d e : ℝ}

/-- The sum of lengths of two vertical segments at distance one is strictly
    less than one. Endpoints may coincide on either or both lines. -/
theorem vertical (hw : Q.w < 1)
    (ha : Q.Contains x a) (hb : Q.Contains x b)
    (hd : Q.Contains (x+1) d) (he : Q.Contains (x+1) e) :
    (b-a)+(e-d) < 1 := by
  have h₁ : Q.c + Q.s*(e-a) < 1 := by linarith only [(Projection.widths hw he ha).1]
  have h₂ : Q.s + Q.c*(b-d) < 1 := by linarith only [(Projection.widths hw hb hd).2]
  linarith only [pair Q.hc Q.hs Q.hcs h₁ h₂]

theorem horizontal (hw : Q.w < 1)
    (ha : Q.Contains a y) (hb : Q.Contains b y)
    (hd : Q.Contains d (y+1)) (he : Q.Contains e (y+1)) :
    (b-a)+(e-d) < 1 := by
  have h₁ : Q.c + Q.s*(b-d) < 1 := by linarith only [(Projection.widths hw hd hb).2]
  have h₂ : Q.s + Q.c*(e-a) < 1 := by linarith only [(Projection.widths hw he ha).1]
  linarith only [pair Q.hc Q.hs Q.hcs h₁ h₂]

/-- For a unit cell, the pair of opposite sides contributes at most one.
    A missing intersection has assigned length zero. -/
private theorem opposite {u v : ℝ} (hu : u ≤ 1) (hv : v ≤ 1)
    (hp : 0 < u → 0 < v → u+v < 1) : u+v ≤ 1 := by
  by_cases h : 0 < u
  · by_cases k : 0 < v
    · exact (hp h k).le
    · linarith
  · linarith

theorem perimeter {u v r t : ℝ} (hu : u ≤ 1) (hv : v ≤ 1) (hr : r ≤ 1) (ht : t ≤ 1)
    (hp : 0 < u → 0 < v → u+v < 1) (hq : 0 < r → 0 < t → r+t < 1) :
    u+v+r+t ≤ 2 := by
  linarith only [opposite hu hv hp, opposite hr ht hq]

/-- For three points in the two projection strips, twice the oriented
    triangle area is smaller than one. No ordering of the points is required. -/
private theorem triangle_strips {A B C D E F a b w : ℝ}
    (hw : w < 1) (p : a ≤ A ∧ A ≤ a+w ∧ b ≤ B ∧ B ≤ b+w)
    (q : a ≤ C ∧ C ≤ a+w ∧ b ≤ D ∧ D ≤ b+w)
    (r : a ≤ E ∧ E ≤ a+w ∧ b ≤ F ∧ F ≤ b+w) :
    (C-A)*(F-B)-(E-A)*(D-B) < 1 := by
  have h₁ : A ≤ C ∧ A ≤ E ∨ C ≤ E ∧ C ≤ A ∨ E ≤ A ∧ E ≤ C := by
    rcases le_total A C with hac | hca
    · rcases le_total A E with hae | hea
      · exact Or.inl ⟨hac, hae⟩
      · exact Or.inr (Or.inr ⟨hea, hea.trans hac⟩)
    · rcases le_total C E with hce | hec
      · exact Or.inr (Or.inl ⟨hce, hca⟩)
      · exact Or.inr (Or.inr ⟨hec.trans hca, hec⟩)
  obtain ⟨pa,pa',pb,pb'⟩ := p
  obtain ⟨qa,qa',qb,qb'⟩ := q
  obtain ⟨ra,ra',rb,rb'⟩ := r
  rcases h₁ with ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩
  · exact Projection.determinant h k (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
  · have f := Projection.determinant (va := D) (vb := F) (vt := B) h k
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    linarith only [f]
  · have f := Projection.determinant (va := F) (vb := B) (vt := D) h k
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    linarith only [f]

private theorem oriented {x₁ y₁ x₂ y₂ x₃ y₃ : ℝ}
    (hw : Q.w < 1) (p : Q.Contains x₁ y₁) (q : Q.Contains x₂ y₂) (r : Q.Contains x₃ y₃) :
    (x₂-x₁)*(y₃-y₁)-(x₃-x₁)*(y₂-y₁) < 1 := by
  unfold Square.Contains Inside at p q r
  have h := triangle_strips hw p q r
  have he := congrArg (fun z : ℝ => z*((x₂-x₁)*(y₃-y₁)-(x₃-x₁)*(y₂-y₁))) Q.hcs
  linarith only [h, he]

theorem triangle {x₁ y₁ x₂ y₂ x₃ y₃ : ℝ}
    (hw : Q.w < 1) (p : Q.Contains x₁ y₁) (q : Q.Contains x₂ y₂) (r : Q.Contains x₃ y₃) :
    |(x₂-x₁)*(y₃-y₁)-(x₃-x₁)*(y₂-y₁)| / 2 < 1/2 := by
  have h := oriented hw p q r
  have k := oriented hw p r q
  have t : |(x₂-x₁)*(y₃-y₁)-(x₃-x₁)*(y₂-y₁)| < 1 :=
    abs_lt.mpr ⟨by linarith only [k], h⟩
  linarith only [t]


/-- A corner and the midpoint of one side exclude any point of the
    parallel midline, including a tangency. -/
theorem no_parallel (hw : Q.w < 1) (o : Q.Contains 0 0) (m : Q.Contains 1 0)
    (x : ℝ) : ¬ Q.Contains x 1 := by
  intro h
  have ha := triangle hw o m h
  norm_num at ha

/-- Grid length of a corner square having a long leg. The three relevant
    segments have lengths 1+e, 1-d and u in local coordinates. -/
theorem grid_long {c s a b w e d u : ℝ}
    (hc : 0 ≤ c) (hs : 0 ≤ s) (hcs : c^2+s^2 = 1) (hw : w < 1)
    (he : 0 ≤ e) (hd : d ≤ 1) (hu : 0 ≤ u)
    (o : Inside c s a b w 0 0) (L : Inside c s a b w (1+e) 0)
    (S : Inside c s a b w 0 (1-d)) (U : Inside c s a b w 1 u) :
    (1+e)+(1-d)+u < 2 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hut, _, _, _, _, hcost, _, _⟩ :=
    corner_estimate hc hs hcs hw he hd hu o L S U
  linarith only [hut, hcost, he]

/-- The possible second chord is along the midline. When it has length
    zero, only the bound for the outer side is needed. -/
private theorem short_pair {a b : ℝ} (ha : a < 1)
    (hp : 0 < b → a+b < 1) : a+b < 1 := by
  rcases le_or_gt b 0 with h | h
  · linarith
  · exact hp h

theorem grid_short {a b u v : ℝ} (ha : a < 1) (hb : b < 1)
    (hp : 0 < u → a+u < 1) (hq : 0 < v → b+v < 1) :
    a+b+u+v < 2 := by
  linarith only [short_pair ha hp, short_pair hb hq]

/-- Scalar consequence of the cover length inequality on the six grid
    lines. R is the length covered by the union of the two other squares. -/
theorem grid {w₁ w₂ w₃ w₄ R : ℝ} (h₁ : w₁ < 2) (h₂ : w₂ < 2)
    (h₃ : w₃ < 2) (h₄ : w₄ < 2) (h : 12 ≤ w₁+w₂+w₃+w₄+R) :
    4 < R := by
  linarith

end SixCover.Chords
