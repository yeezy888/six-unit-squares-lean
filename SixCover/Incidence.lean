import SixCover.Scaling
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card

/-! Corner selection and counting midpoints, without uniqueness of assignments. -/
noncomputable section
namespace SixCover

theorem distance {C : Square} {a b x y : ℝ} (hw : C.w < 1)
    (hp : C.Contains a b) (hq : C.Contains x y) :
    (a-x)^2+(b-y)^2 < 2 := by
  have h := Projection.widths hw hp hq
  have k := Projection.widths hw hq hp
  have u : (C.c*a+C.s*b-(C.c*x+C.s*y))^2 < 1 := by
    nlinarith only [h.1,k.1,mul_pos (sub_pos.mpr h.1) (sub_pos.mpr k.1)]
  have v : (-C.s*a+C.c*b-(-C.s*x+C.c*y))^2 < 1 := by
    nlinarith only [h.2,k.2,mul_pos (sub_pos.mpr h.2) (sub_pos.mpr k.2)]
  linarith only [u,v,congrArg (fun t : ℝ => t*((a-x)^2+(b-y)^2)) C.hcs]

abbrev Index := Bool × Bool
def signR (i : Bool) : ℝ := if i then 1 else -1
def vertex (i : Index) := (signR i.1,signR i.2)
def mid (i : Index) : ℝ × ℝ :=
  if i.1 then (0,signR i.2) else (signR i.2,0)
def Holds (C : Square) (p : ℝ × ℝ) := C.Contains p.1 p.2

theorem distinct_vertices {C : Square} (hw : C.w < 1) {i j : Index}
    (hi : Holds C (vertex i)) (hj : Holds C (vertex j)) : i = j := by
  have h := distance hw hi hj
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [vertex,signR] at h <;> rfl

theorem distinct_midpoints {C : Square} (hw : C.w < 1) {i j : Index}
    (hi : Holds C (mid i)) (hj : Holds C (mid j)) : i = j := by
  have h := distance hw hi hj
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [mid,signR] at h <;> rfl

theorem off_center {C : Square} (hw : C.w < 1) {i : Index}
    (hi : Holds C (vertex i)) : ¬ C.Contains 0 0 := by
  intro ho
  have h := distance hw hi ho
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [vertex,signR] at h

abbrev Family := Fin 6 → Square
abbrev Owners := Index → Fin 6

def owned (P : Family) (V : Owners) (i : Index) := ∃ j : Index, Holds (P (V j)) (mid i)
open scoped Classical in
def marked (P : Family) (V : Owners) := Finset.univ.filter (owned P V)

structure Selection (P : Family) (V : Owners) : Prop where
  vertices : ∀ i, Holds (P (V i)) (vertex i)
  different : Function.Injective V
  away : ∀ i, ¬ (P (V i)).Contains 0 0

theorem choose_corners (P : Family) (hw : ∀ i, (P i).w < 1) (hc : Covers 1 P) :
    ∃ V, Selection P V := by
  have each : ∀ i, ∃ k, Holds (P k) (vertex i) := by
    rintro ⟨a,b⟩
    apply hc
    all_goals cases a <;> cases b <;> norm_num [vertex,signR]
  choose V hv using each
  refine ⟨V,hv,?_,fun i => off_center (hw _) (hv i)⟩
  intro i j h
  have t := hv i
  rw [h] at t
  exact distinct_vertices (hw _) t (hv j)

theorem count_midpoints (P : Family) (hw : ∀ i, (P i).w < 1) (hc : Covers 1 P)
    (V : Owners) (hv : Selection P V) :
    (marked P V).card = 2 ∨ (marked P V).card = 3 ∨ (marked P V).card = 4 := by
  classical
  have each : ∀ i, ∃ k, Holds (P k) (mid i) := by
    rintro ⟨a,b⟩
    apply hc
    all_goals cases a <;> cases b <;> norm_num [mid,signR]
  choose W hm using each
  have inj : Function.Injective W := by
    intro i j h
    have t := hm i
    rw [h] at t
    exact distinct_midpoints (hw _) t (hm j)
  let R := Finset.univ \ Finset.univ.image V
  have nr : R.card = 2 := by
    unfold R
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_image_of_injective _ hv.different]
    simp [Index]
  have map : Set.MapsTo W ↑(Finset.univ \ marked P V) (↑R) := by
    intro i hi
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
    intro h
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
    apply (Finset.mem_sdiff.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,hj.symm ▸ hm i⟩
  have bnd := Finset.card_le_card_of_injOn W map inj.injOn
  rw [nr] at bnd
  have sum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (marked P V))
  have n : (Finset.univ : Finset Index).card = 4 := by simp [Index]
  rw [n] at sum
  omega

end SixCover
