import SixCover.Cases
import SixCover.Cycle

/-!
Interface between incidence counting and the four geometric branches.
SixCover.Complete supplies the proof of Reduction and the final results.
-/
noncomputable section
namespace SixCover
open Cycle

def UnitCoverable (L : ℝ) : Prop :=
  ∃ P : Family, (∀ i, (P i).w = 1) ∧ Covers (L/2) P

def Normalized (P : Family) : Prop := (∀ i, (P i).w < 1) ∧ Covers 1 P

def Adjacent (P : Family) (V : Owners) : Prop :=
  Missing P V = {L,B} ∨ Missing P V = {B,R} ∨
  Missing P V = {R,T} ∨ Missing P V = {T,L}

def Opposite (P : Family) (V : Owners) : Prop :=
  Missing P V = {L,R} ∨ Missing P V = {B,T}

def Wedge.family {C : Square} {a h Δ : ℝ} (w : Wedge C a h Δ) (i : Fin 6) : Square :=
  match i.val with
  | 0 => w.Q₁
  | 1 => w.Q₂
  | 2 => w.Q₃
  | 3 => w.Q₄
  | 4 => w.F
  | _ => C

/-- Only rotations and reflections of the target and relabelling are allowed. -/
def Reframing (P Q : Family) : Prop :=
  ∃ (f : Fin 6 ≃ Fin 6) (swap : Bool) (s t : ℝ), s^2 = 1 ∧ t^2 = 1 ∧
    ∀ i x y, (Q i).Contains x y ↔
      (P (f i)).Contains (s * (if swap then y else x)) (t * (if swap then x else y))

def Oriented (P : Family) : Prop :=
  (∃ C a z l r u d Δ S₁ S₂ b j, ∃ p : UpperData C a z l r u d Δ S₁ S₂ b j,
    Reframing P p.w.family) ∨
  (∃ C a z h β Δ d S₁ S₂ b, ∃ p : LowerData C a z h β Δ d S₁ S₂ b,
    Reframing P p.w.family)

theorem no_oriented (P : Family) : ¬ Oriented P := by
  rintro (⟨_,_,_,_,_,_,_,_,_,_,_,_,p,_⟩|⟨_,_,_,_,_,_,_,_,_,_,p,_⟩)
  · exact no_upper p
  · exact no_lower p

/-- Geometric statements proved in Complete and Orient. See sections 2–6 and the extraction
of the hypotheses of the two alternatives in section 8. -/
structure Reduction : Prop where
  cyclic : ∀ P V, Normalized P → Selection P V → (marked P V).card = 4 →
    Forward P V ∨ Reverse P V → False
  adjacent : ∀ P V, Normalized P → Selection P V → (marked P V).card = 2 →
    Adjacent P V → False
  opposite : ∀ P V, Normalized P → Selection P V → (marked P V).card = 2 →
    Opposite P V → False
  three : ∀ P V, Normalized P → Selection P V → (marked P V).card = 3 →
    (∃! i : Index, i ∉ marked P V) → Oriented P

theorem normalized_of_reduction (red : Reduction) (P : Family) : ¬ Normalized P := by
  intro norm
  obtain ⟨V,hv⟩ := choose_corners P norm.1 norm.2
  rcases count_midpoints P norm.1 norm.2 V hv with h | h | h
  · rcases Cycle.two h with ha | ho
    · exact red.adjacent P V norm hv h ha
    · exact red.opposite P V norm hv h ho
  · exact no_oriented P (red.three P V norm hv h (one_missing h))
  · exact red.cyclic P V norm hv h (four norm.1 hv h)

/-- Conditional upper bound. -/
theorem upper_of_reduction (red : Reduction) {L : ℝ} (cover : UnitCoverable L) : L ≤ 2 := by
  by_contra! h
  obtain ⟨Q,hw,hc⟩ := cover
  obtain ⟨P,hp,h⟩ := scale h Q hw hc
  exact normalized_of_reduction red P ⟨hp,h⟩

/-- The lower bound requires no reduction hypothesis. -/
theorem two_coverable : UnitCoverable 2 := attainable

/-- Conditional maximum formulation, stronger than the corresponding supremum. -/
theorem maximum_of_reduction (red : Reduction) :
    IsGreatest {L : ℝ | UnitCoverable L} 2 :=
  ⟨two_coverable, fun _ hl => upper_of_reduction red hl⟩

end SixCover
