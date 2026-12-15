import SixCover.Orient
import SixCover.Cyc4
import SixCover.Adj
import SixCover.Opp
import SixCover.Rotation

/-! The four geometric reductions and the unconditional covering theorem. -/
noncomputable section
namespace SixCover
open Cycle
variable {P : Family} {V : Owners}

theorem cyclic_impossible (hn : Normalized P) (hv : Selection P V)
    (h : Forward P V ∨ Reverse P V) : False :=
  cyclic_reduce (@cyclic_std) hn hv h

theorem adjacent_impossible (hn : Normalized P) (hv : Selection P V)
    (h : Adjacent P V) : False :=
  adj_reduce (@adjacent_std) hn hv h

theorem opposite_impossible (hn : Normalized P) (hv : Selection P V)
    (h : Opposite P V) : False :=
  opp_reduce (@opposite_std) hn hv h

/-- All four fields are proved with the statements of Main.lean unchanged.
The last proof explicitly extracts the relabelling and the geometric data. -/
theorem reduction : Reduction where
  cyclic := fun _ _ hn hv _ h => cyclic_impossible hn hv h
  adjacent := fun _ _ hn hv _ h => adjacent_impossible hn hv h
  opposite := fun _ _ hn hv _ h => opposite_impossible hn hv h
  three := fun _ _ hn hv h _ => three_oriented hn hv h

/-- The six side lengths in this normalized statement need not coincide. -/
theorem normalized_impossible (P : Family) : ¬ Normalized P :=
  normalized_of_reduction reduction P

theorem upper {L : ℝ} (h : UnitCoverable L) : L ≤ 2 :=
  upper_of_reduction reduction h

theorem maximum : IsGreatest {L : ℝ | UnitCoverable L} 2 :=
  maximum_of_reduction reduction

/-- A missing point for six arbitrary closed unit squares. The target
has any centre and any orthonormal frame. -/
theorem uncovered_point (T : Placement) {L : ℝ} (h : 2 < L) (P : Fin 6 → RawUnit) :
    ∃ x y : ℝ, T.Contains L x y ∧ ∀ i, ¬ (P i).Contains x y := by
  by_contra! hc
  exact h.not_ge (upper (raw_iff.mp ((at_iff T).mp ⟨P,hc⟩)))

theorem no_cover (T : Placement) {L : ℝ} (h : 2 < L) : ¬ AtCoverable T L := by
  rintro ⟨P,hP⟩
  obtain ⟨x,y,ht,hf⟩ := uncovered_point T h P
  obtain ⟨i,hi⟩ := hP x y ht
  exact hf i hi

theorem at_maximum (T : Placement) :
    IsGreatest {L : ℝ | 0 < L ∧ AtCoverable T L} 2 :=
  ⟨⟨by norm_num,(at_iff T).mpr raw_two_coverable⟩,
    fun _ h => upper (raw_iff.mp ((at_iff T).mp h.2))⟩

/-- Maximum over positive side lengths, with all squares free to move. -/
theorem world_maximum : IsGreatest {L : ℝ | 0 < L ∧ WorldCoverable L} 2 :=
  ⟨⟨by norm_num,world_iff.mpr raw_two_coverable⟩,
    fun _ h => upper (raw_iff.mp (world_iff.mp h.2))⟩

theorem S6_eq_two : sSup {L : ℝ | 0 < L ∧ WorldCoverable L} = 2 :=
  world_maximum.csSup_eq

end SixCover
