import SixCover.Main

/-!
The two coordinates of a unit direction can have either sign. Changing
the names and signs of the two projection axes preserves the underlying
point set. A separate rigid change of coordinates handles the location
and orientation of the target.
-/
noncomputable section
namespace SixCover

/-- A unit square with a signed orthonormal frame and arbitrary lower
endpoints for both projection intervals. -/
structure RawUnit where
  c : ℝ
  s : ℝ
  a : ℝ
  b : ℝ
  hcs : c^2+s^2 = 1

def RawUnit.Contains (Q : RawUnit) (x y : ℝ) : Prop :=
  Inside Q.c Q.s Q.a Q.b 1 x y

def RawCoverable (L : ℝ) : Prop :=
  ∃ P : Fin 6 → RawUnit, ∀ x y : ℝ, -(L/2) ≤ x → x ≤ L/2 → -(L/2) ≤ y → y ≤ L/2 →
    ∃ i, (P i).Contains x y

/-- Orient the first axis into the closed first quadrant. On a reversed
axis the interval [a,a+1] is replaced by [-a-1,-a]. -/
theorem RawUnit.canonical (Q : RawUnit) :
    ∃ R : Square, R.w = 1 ∧ ∀ x y, Q.Contains x y ↔ R.Contains x y := by
  rcases le_total 0 Q.c with hc|hc <;> rcases le_total 0 Q.s with hs|hs
  · exact ⟨⟨Q.c,Q.s,Q.a,Q.b,1,hc,hs,Q.hcs,by norm_num⟩,rfl,fun _ _ => Iff.rfl⟩
  · refine ⟨⟨-Q.s,Q.c,Q.b,-Q.a-1,1,neg_nonneg.mpr hs,hc,
      by linarith only [Q.hcs],by norm_num⟩,rfl,?_⟩
    intro x y
    simp only [Square.Contains,RawUnit.Contains,Inside]
    constructor <;> rintro ⟨a,b,c,d⟩ <;> exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · refine ⟨⟨Q.s,-Q.c,-Q.b-1,Q.a,1,hs,neg_nonneg.mpr hc,
      by linarith only [Q.hcs],by norm_num⟩,rfl,?_⟩
    intro x y
    simp only [Square.Contains,RawUnit.Contains,Inside]
    constructor <;> rintro ⟨a,b,c,d⟩ <;> exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · refine ⟨⟨-Q.c,-Q.s,-Q.a-1,-Q.b-1,1,neg_nonneg.mpr hc,neg_nonneg.mpr hs,
      by linarith only [Q.hcs],by norm_num⟩,rfl,?_⟩
    intro x y
    simp only [Square.Contains,RawUnit.Contains,Inside]
    constructor <;> rintro ⟨a,b,c,d⟩ <;> exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def Square.rawUnit (Q : Square) : RawUnit := ⟨Q.c,Q.s,Q.a,Q.b,Q.hcs⟩

theorem raw_iff {L : ℝ} : RawCoverable L ↔ UnitCoverable L := by
  constructor
  · rintro ⟨P,hP⟩
    let R : Family := fun i => (P i).canonical.choose
    have spec (i : Fin 6) : (R i).w=1 ∧ ∀ x y, (P i).Contains x y ↔ (R i).Contains x y :=
      (P i).canonical.choose_spec
    refine ⟨R,fun i => (spec i).1,?_⟩
    intro x y l r b t
    obtain ⟨i,h⟩ := hP x y l r b t
    exact ⟨i,((spec i).2 _ _).mp h⟩
  · rintro ⟨P,hw,hP⟩
    refine ⟨fun i => (P i).rawUnit,?_⟩
    intro x y l r b t
    obtain ⟨i,h⟩ := hP x y l r b t
    unfold Square.Contains at h
    rw [hw i] at h
    exact ⟨i,h⟩

theorem raw_two_coverable : RawCoverable 2 := raw_iff.mpr two_coverable

/-- The coordinate change places the centre at (x,y) and sends the first
coordinate axis to (c,s). -/
structure Placement where
  x : ℝ
  y : ℝ
  c : ℝ
  s : ℝ
  hcs : c^2+s^2 = 1

namespace Placement
variable (T : Placement)

def X (u v : ℝ) := T.x+T.c*u-T.s*v
def Y (u v : ℝ) := T.y+T.s*u+T.c*v
def U (x y : ℝ) := T.c*(x-T.x)+T.s*(y-T.y)
def V (x y : ℝ) := -T.s*(x-T.x)+T.c*(y-T.y)

@[simp] theorem ux (u v : ℝ) : T.U (T.X u v) (T.Y u v) = u := by
  unfold U X Y
  linarith only [congrArg (fun z : ℝ => z*u) T.hcs]

@[simp] theorem vy (u v : ℝ) : T.V (T.X u v) (T.Y u v) = v := by
  unfold V X Y
  linarith only [congrArg (fun z : ℝ => z*v) T.hcs]

def Contains (L x y : ℝ) : Prop :=
  -(L/2) ≤ T.U x y ∧ T.U x y ≤ L/2 ∧ -(L/2) ≤ T.V x y ∧ T.V x y ≤ L/2

/-- Express a world-coordinate square in the coordinates of the target. -/
def pull (Q : RawUnit) : RawUnit :=
  ⟨Q.c*T.c+Q.s*T.s, -Q.c*T.s+Q.s*T.c,
    Q.a-Q.c*T.x-Q.s*T.y,Q.b+Q.s*T.x-Q.c*T.y,by
    calc
      _ = (Q.c^2+Q.s^2)*(T.c^2+T.s^2) := by ring
      _ = 1 := by rw [Q.hcs,T.hcs,one_mul]⟩

theorem pull_mem (Q : RawUnit) (u v : ℝ) :
    (T.pull Q).Contains u v ↔ Q.Contains (T.X u v) (T.Y u v) := by
  simp only [X,Y,RawUnit.Contains,pull,Inside]
  constructor <;> rintro ⟨a,b,c,d⟩ <;> exact ⟨by linarith,by linarith,by linarith,by linarith⟩

/-- The inverse placement maps world coordinates to the target axes. -/
def inv : Placement :=
  ⟨-T.c*T.x-T.s*T.y,T.s*T.x-T.c*T.y,T.c,-T.s,by linarith only [T.hcs]⟩

theorem inv_X (x y : ℝ) : T.inv.X x y = T.U x y := by
  simp only [inv,X,U]
  ring

theorem inv_Y (x y : ℝ) : T.inv.Y x y = T.V x y := by
  simp only [inv,Y,V]
  ring

end Placement

/-- A fixed square target with an arbitrary centre and an arbitrary unit
direction for its first axis. -/
def AtCoverable (T : Placement) (L : ℝ) : Prop :=
  ∃ P : Fin 6 → RawUnit, ∀ x y, T.Contains L x y → ∃ i, (P i).Contains x y

theorem at_iff (T : Placement) {L : ℝ} : AtCoverable T L ↔ RawCoverable L := by
  constructor
  · rintro ⟨P,hP⟩
    refine ⟨fun i => T.pull (P i),?_⟩
    intro u v l r b t
    obtain ⟨i,h⟩ := hP (T.X u v) (T.Y u v)
      (by simpa [Placement.Contains] using And.intro l ⟨r,b,t⟩)
    exact ⟨i,(T.pull_mem _ _ _).mpr h⟩
  · rintro ⟨P,hP⟩
    refine ⟨fun i => T.inv.pull (P i),?_⟩
    rintro x y ⟨l,r,b,t⟩
    obtain ⟨i,h⟩ := hP (T.U x y) (T.V x y) l r b t
    refine ⟨i,(T.inv.pull_mem _ _ _).mpr ?_⟩
    rwa [T.inv_X,T.inv_Y]

def WorldCoverable (L : ℝ) : Prop := ∃ T, AtCoverable T L

theorem world_iff {L : ℝ} : WorldCoverable L ↔ RawCoverable L := by
  constructor
  · rintro ⟨T,h⟩
    exact (at_iff T).mp h
  · intro h
    let T : Placement := ⟨0,0,1,0,by norm_num⟩
    exact ⟨T,(at_iff T).mpr h⟩

/-- Decode the tile index directly from its lower left corner. -/
private lemma row_index (i : Fin 6) :
    2*((rowCover i).a+1)+3*((rowCover i).b+1) = (i.val : ℝ) := by
  obtain ⟨i,hi⟩ := i
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [rowCover,Square.unitAt]

theorem rowCover_injective : Function.Injective rowCover := by
  intro i j h
  have v := row_index i
  rw [h,row_index] at v
  exact Fin.ext (by exact_mod_cast v.symm)

private lemma row_lower {i j : Fin 6}
    (h : ∀ x y, (rowCover i).Contains x y → (rowCover j).Contains x y) :
    j.val ≤ i.val := by
  have hi : (rowCover i).Contains (rowCover i).a (rowCover i).b := by
    simp [rowCover,Square.unitAt,Square.Contains,Inside]
  obtain ⟨ha,_,hb,_⟩ := h _ _ hi
  change (rowCover j).a ≤ 1*(rowCover i).a+0*(rowCover i).b at ha
  change (rowCover j).b ≤ -0*(rowCover i).a+1*(rowCover i).b at hb
  have hj : (j.val : ℝ) ≤ (i.val : ℝ) := by
    rw [← row_index,← row_index]
    linarith only [ha,hb]
  exact_mod_cast hj

/-- The six point sets are distinct, even if square descriptions are
identified up to changes of the two projection axes. -/
theorem rowCover_distinct {i j : Fin 6}
    (h : ∀ x y, (rowCover i).Contains x y ↔ (rowCover j).Contains x y) : i=j :=
  Fin.ext (le_antisymm (row_lower (fun x y => (h x y).mpr))
    (row_lower (fun x y => (h x y).mp)))

/-- The extremal construction, with pointwise distinctness of all six
tiles, in the original world coordinates of any given target placement. -/
theorem at_two_distinct (T : Placement) :
    ∃ P : Fin 6 → RawUnit,
      (∀ x y, T.Contains 2 x y → ∃ i, (P i).Contains x y) ∧
      (∀ i j, (∀ x y, (P i).Contains x y ↔ (P j).Contains x y) → i=j) := by
  let P := fun i => T.inv.pull (rowCover i).rawUnit
  have mem (i : Fin 6) (x y : ℝ) :
      (P i).Contains x y ↔ (rowCover i).Contains (T.U x y) (T.V x y) := by
    unfold P
    rw [T.inv.pull_mem,T.inv_X,T.inv_Y]
    rfl
  have cover : Covers (2/2) rowCover := by
    intro u v l r b t
    rcases le_total u 0 with h|h <;> rcases le_total v 0 with k|k
    · refine ⟨0,?_⟩
      change (Square.unitAt (-1) (-1)).Contains u v
      apply Square.unit_contains <;> linarith
    · refine ⟨3,?_⟩
      change (Square.unitAt (-1) 0).Contains u v
      apply Square.unit_contains <;> linarith
    · refine ⟨2,?_⟩
      change (Square.unitAt 0 (-1)).Contains u v
      apply Square.unit_contains <;> linarith
    · refine ⟨5,?_⟩
      change (Square.unitAt 0 0).Contains u v
      apply Square.unit_contains <;> linarith
  refine ⟨P,?_,?_⟩
  · rintro x y ⟨l,r,b,t⟩
    obtain ⟨i,h⟩ := cover (T.U x y) (T.V x y) l r b t
    exact ⟨i,(mem _ _ _).mpr h⟩
  · intro i j h
    apply rowCover_distinct
    intro u v
    simpa only [mem,T.ux,T.vy] using h (T.X u v) (T.Y u v)

end SixCover
