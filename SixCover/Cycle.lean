import SixCover.Incidence

/-! The two cyclic assignments of four midpoints and the two types of missing pairs. -/
noncomputable section
namespace SixCover
namespace Cycle

/-- Corners are indexed by the signs of their two coordinates. The first bit of
    a midpoint index selects the vertical (true) or horizontal (false) axis. -/
abbrev BL : Index := (false,false)
abbrev BR : Index := (true,false)
abbrev TR : Index := (true,true)
abbrev TL : Index := (false,true)
abbrev B : Index := (true,false)
abbrev R : Index := (false,true)
abbrev T : Index := (true,true)
abbrev L : Index := (false,false)

def Has (P : Family) (V : Owners) (i j : Index) : Prop := Holds (P (V i)) (mid j)

def Forward (P : Family) (V : Owners) : Prop :=
  Has P V BL B ∧ Has P V BR R ∧ Has P V TR T ∧ Has P V TL L

def Reverse (P : Family) (V : Owners) : Prop :=
  Has P V BL L ∧ Has P V TL T ∧ Has P V TR R ∧ Has P V BR B

variable {P : Family} {V : Owners}

/-- A midpoint covered by a selected corner has a host at one of the
    endpoints of the corresponding side. -/
theorem endpoints (hw : ∀ i, (P i).w < 1) (hv : Selection P V)
    {i : Index} (hi : i ∈ marked P V) :
    if i.1 then
      Has P V (false,i.2) i ∨ Has P V (true,i.2) i
    else
      Has P V (i.2,false) i ∨ Has P V (i.2,true) i := by
  classical
  obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hi).2
  have h := distance (hw _) (hv.vertices j) hj
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [mid,vertex,signR] at h
  all_goals first | exact Or.inl hj | exact Or.inr hj

theorem four (hw : ∀ i, (P i).w < 1) (hv : Selection P V)
    (hk : (marked P V).card = 4) : Forward P V ∨ Reverse P V := by
  have all : ∀ i, i ∈ marked P V := by
    rw [Finset.eq_univ_of_card (marked P V) (by rw [hk]; simp [Index])]
    exact Finset.mem_univ
  have hb : Has P V BL B ∨ Has P V BR B := endpoints hw hv (all B)
  have hr : Has P V BR R ∨ Has P V TR R := endpoints hw hv (all R)
  have ht : Has P V TL T ∨ Has P V TR T := endpoints hw hv (all T)
  have hl : Has P V BL L ∨ Has P V TL L := endpoints hw hv (all L)
  have single {i j k : Index} (p : Has P V i j) (r : Has P V i k) : j = k :=
    distinct_midpoints (hw _) p r
  rcases hb with h | h
  · have l := hl.resolve_left (fun t => (by decide : B ≠ L) (single h t))
    have t := ht.resolve_left (fun t => (by decide : L ≠ T) (single l t))
    have r := hr.resolve_right (fun t' => (by decide : T ≠ R) (single t t'))
    exact Or.inl ⟨h,r,t,l⟩
  · have r := hr.resolve_left (fun t => (by decide : B ≠ R) (single h t))
    have t := ht.resolve_right (fun t => (by decide : R ≠ T) (single r t))
    have l := hl.resolve_right (fun t' => (by decide : T ≠ L) (single t t'))
    exact Or.inr ⟨l,t,r,h⟩

/-- These assignments cannot hold simultaneously, even when one of the
    two remaining tiles also covers a midpoint. -/
theorem exclusive (hw : ∀ i, (P i).w < 1) (hf : Forward P V) (hr : Reverse P V) :
    False := by
  have h : B = L := distinct_midpoints (hw _) hf.1 hr.1
  exact (by decide : B ≠ L) h

def Missing (P : Family) (V : Owners) := Finset.univ \ marked P V

theorem two (hk : (marked P V).card = 2) :
    (Missing P V = {L,B} ∨ Missing P V = {B,R} ∨
     Missing P V = {R,T} ∨ Missing P V = {T,L}) ∨
    (Missing P V = {L,R} ∨ Missing P V = {B,T}) := by
  have h : (Missing P V).card = 2 := by
    unfold Missing
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hk]
    simp [Index]
  obtain ⟨⟨a,b⟩,⟨c,d⟩,hne,heq⟩ := Finset.card_eq_two.mp h
  rw [heq]
  cases a <;> cases b <;> cases c <;> cases d <;> first | exact False.elim (hne rfl) | decide

theorem one_missing (hk : (marked P V).card = 3) : ∃! i : Index, i ∉ marked P V := by
  have h : (Missing P V).card = 1 := by
    unfold Missing
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hk]
    simp [Index]
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
  have eq (j : Index) : j ∉ marked P V ↔ j = i := by
    have hmem : j ∈ Missing P V ↔ j = i := by rw [hi, Finset.mem_singleton]
    simpa [Missing] using hmem
  exact ⟨i,(eq i).mpr rfl,fun j hj => (eq j).mp hj⟩

/-- For any direction of the missing midpoint, the other three midpoints
    have hosts at adjacent corners. -/
theorem three_endpoints (hw : ∀ i, (P i).w < 1) (hv : Selection P V)
    (hk : (marked P V).card = 3) {i j : Index} (hi : i ∉ marked P V) (hne : j ≠ i) :
    if j.1 then
      Has P V (false,j.2) j ∨ Has P V (true,j.2) j
    else
      Has P V (j.2,false) j ∨ Has P V (j.2,true) j := by
  have hj : j ∈ marked P V := by
    by_contra hn
    exact hne ((one_missing hk).unique hn hi)
  exact endpoints hw hv hj

/-- For the missing bottom midpoint, choose the top-left host whenever
    possible. The opposite vertical side can have two hosts. -/
theorem three (hw : ∀ i, (P i).w < 1) (hv : Selection P V)
    (hk : (marked P V).card = 3) (hB : B ∉ marked P V) :
    (Has P V TL T ∧ Has P V BL L ∧ (Has P V BR R ∨ Has P V TR R)) ∨
    (¬ Has P V TL T ∧ Has P V TR T ∧ Has P V BR R ∧ (Has P V TL L ∨ Has P V BL L)) := by
  have ht : Has P V TL T ∨ Has P V TR T :=
    three_endpoints hw hv hk hB (by decide : T ≠ B)
  have hl : Has P V BL L ∨ Has P V TL L :=
    three_endpoints hw hv hk hB (by decide : L ≠ B)
  have hr : Has P V BR R ∨ Has P V TR R :=
    three_endpoints hw hv hk hB (by decide : R ≠ B)
  have single {i j k : Index} (p : Has P V i j) (r : Has P V i k) : j = k :=
    distinct_midpoints (hw _) p r
  by_cases h : Has P V TL T
  · have h₁ := hl.resolve_right (fun t => (by decide : T ≠ L) (single h t))
    exact Or.inl ⟨h, h₁, hr⟩
  · have h₂ := ht.resolve_left h
    have h₃ := hr.resolve_right (fun t => (by decide : T ≠ R) (single h₂ t))
    exact Or.inr ⟨h, h₂, h₃, hl.symm⟩

end Cycle
end SixCover
