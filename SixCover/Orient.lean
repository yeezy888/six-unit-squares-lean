import SixCover.Front
import SixCover.Three

/-! Extraction of the original Oriented witness with a permutation of Fin 6.
The proof carries the map of the actual tiles through every symmetry. -/
noncomputable section
namespace SixCover
open Cycle
variable {P : Family} {V : Owners} {A B D E C F : Square}

namespace Front

lemma standard (p : Frame A B D E C F) (f : Reframing P (pack A B D E C F))
    (hB : Free A B D E 0 (-1)) (h₁ : A.Contains (-1) 0) (h₄ : E.Contains 0 1)
    (hr : B.Contains 1 0 ∨ D.Contains 1 0) : Oriented P := by
  rcases Three.from_frame p hB h₁ h₄ hr with h|h
  · exact h.joined.oriented f
  · exact h.joined.oriented f.exchange

lemma orient (p : Frame A B D E C F) (f : Reframing P (pack A B D E C F))
    (hb : Free A B D E 0 (-1)) (ht : Fixed p 0 1)
    (hl : Fixed p (-1) 0) (hr : Fixed p 1 0) : Oriented P := by
  have tl := left p hl
  have tr := right p hr
  rcases top p ht with he|hd
  · exact standard p f hb (tl.resolve_right (fun h => by linarith only [distance p.e he h])) he tr
  · have br := tr.resolve_right (fun h => by linarith only [distance p.d hd h])
    apply standard p.flipX f.flipX
    · simp only [Free,Square.flipX_mem,neg_zero]; exact ⟨hb.2.1,hb.1,hb.2.2.2,hb.2.2.1⟩
    · simpa using br
    · simpa using hd
    · simpa using tl

end Front
open Front
set_option maxHeartbeats 900000

theorem three_oriented (hn : Normalized P) (hv : Selection P V)
    (h : (marked P V).card = 3) : Oriented P := by
  obtain ⟨C,F,p,f⟩ := frame_reindexed hn hv
  have h' : (Missing P V).card = 1 := by
    unfold Missing
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),h]
    simp [Index]
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h'
  have ht : Missing P V = {Cycle.B} ∨ Missing P V = {Cycle.R} ∨
      Missing P V = {Cycle.T} ∨ Missing P V = {Cycle.L} := by
    rw [hi]
    rcases i with ⟨s,t⟩
    cases s <;> cases t <;> decide
  rcases ht with hm|hm|hm|hm
  · have hl := (free_iff_missing (P:=P) (V:=V) (i:=Cycle.B)).mpr (by rw [hm]; decide)
    have h0 := (fixed_iff (P:=P) (V:=V) p Cycle.T).mpr (by rw [hm]; decide)
    have h1 := (fixed_iff (P:=P) (V:=V) p Cycle.L).mpr (by rw [hm]; decide)
    have h2 := (fixed_iff (P:=P) (V:=V) p Cycle.R).mpr (by rw [hm]; decide)
    apply Front.orient p f
    all_goals simp [Fixed, Free, mid,signR] at hl h0 h1 h2 ⊢
    all_goals tauto
  · have hl := (free_iff_missing (P:=P) (V:=V) (i:=Cycle.R)).mpr (by rw [hm]; decide)
    have h0 := (fixed_iff (P:=P) (V:=V) p Cycle.L).mpr (by rw [hm]; decide)
    have h1 := (fixed_iff (P:=P) (V:=V) p Cycle.B).mpr (by rw [hm]; decide)
    have h2 := (fixed_iff (P:=P) (V:=V) p Cycle.T).mpr (by rw [hm]; decide)
    apply Front.orient p.flipX.swap f.flipX.swap
    all_goals simp [Fixed, Free, mid,signR] at hl h0 h1 h2 ⊢
    all_goals tauto
  · have hl := (free_iff_missing (P:=P) (V:=V) (i:=Cycle.T)).mpr (by rw [hm]; decide)
    have h0 := (fixed_iff (P:=P) (V:=V) p Cycle.B).mpr (by rw [hm]; decide)
    have h1 := (fixed_iff (P:=P) (V:=V) p Cycle.L).mpr (by rw [hm]; decide)
    have h2 := (fixed_iff (P:=P) (V:=V) p Cycle.R).mpr (by rw [hm]; decide)
    apply Front.orient p.flipY f.flipY
    all_goals simp [Fixed, Free, mid,signR] at hl h0 h1 h2 ⊢
    all_goals tauto
  · have hl := (free_iff_missing (P:=P) (V:=V) (i:=Cycle.L)).mpr (by rw [hm]; decide)
    have h0 := (fixed_iff (P:=P) (V:=V) p Cycle.R).mpr (by rw [hm]; decide)
    have h1 := (fixed_iff (P:=P) (V:=V) p Cycle.B).mpr (by rw [hm]; decide)
    have h2 := (fixed_iff (P:=P) (V:=V) p Cycle.T).mpr (by rw [hm]; decide)
    apply Front.orient p.swap f.swap
    all_goals simp [Fixed, Free, mid,signR] at hl h0 h1 h2 ⊢
    all_goals tauto

end SixCover
