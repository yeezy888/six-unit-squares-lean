import SixCover.Symm

/-! The six positions are lower left, lower right, upper right, upper left,
the other residual square and the central square, in that order. -/
noncomputable section
namespace SixCover
open Cycle

def pack (A B D E C F : Square) (i : Fin 6) : Square :=
  match i.val with
  | 0 => A
  | 1 => B
  | 2 => D
  | 3 => E
  | 4 => F
  | _ => C

lemma fin6_cases (i : Fin 6) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by
  revert i
  decide

namespace Reframing
variable {P : Family} {A B D E C F : Square}

lemma start {V : Owners} {i j : Fin 6}
    (h : ∀ k, (∃ l, V l = k) ∨ k = i ∨ k = j) :
    Reframing P (pack (P (V BL)) (P (V BR)) (P (V TR)) (P (V TL)) (P i) (P j)) := by
  let m : Fin 6 → Fin 6 := fun n => match n.val with
    | 0 => V BL
    | 1 => V BR
    | 2 => V TR
    | 3 => V TL
    | 4 => j
    | _ => i
  have surj : Function.Surjective m := by
    intro k
    rcases h k with ⟨⟨s,t⟩,rfl⟩ | rfl | rfl
    · cases s <;> cases t
      · exact ⟨0,rfl⟩
      · exact ⟨3,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
    · exact ⟨5,rfl⟩
    · exact ⟨4,rfl⟩
  refine ⟨Equiv.ofBijective m (Finite.surjective_iff_bijective.mp surj),false,1,1,
    by norm_num,by norm_num,?_⟩
  intro n x y
  simp only [Bool.false_eq_true,if_false,one_mul]
  rcases fin6_cases n with rfl|rfl|rfl|rfl|rfl|rfl <;> exact Iff.rfl

lemma exchange (p : Reframing P (pack A B D E C F)) :
    Reframing P (pack A B D E F C) := by
  obtain ⟨f,b,s,t,hs,ht,h⟩ := p
  let m : Equiv.Perm (Fin 6) := Equiv.swap 4 5
  refine ⟨m.trans f,b,s,t,hs,ht,?_⟩
  intro i x y
  refine Iff.trans ?_ (h (m i) x y)
  rcases fin6_cases i with rfl|rfl|rfl|rfl|rfl|rfl <;> exact Iff.rfl

lemma flipX (p : Reframing P (pack A B D E C F)) :
    Reframing P (pack B.flipX A.flipX E.flipX D.flipX C.flipX F.flipX) := by
  obtain ⟨f,b,s,t,hs,ht,h⟩ := p
  let m : Equiv.Perm (Fin 6) := (Equiv.swap 0 1).trans (Equiv.swap 2 3)
  have z (i : Fin 6) (x y : ℝ) :
      (pack B.flipX A.flipX E.flipX D.flipX C.flipX F.flipX i).Contains x y ↔
        (pack A B D E C F (m i)).Contains (-x) y := by
    rcases fin6_cases i with rfl|rfl|rfl|rfl|rfl|rfl <;> exact Square.flipX_mem _ _ _
  cases b
  · refine ⟨m.trans f,false,-s,t,by simpa using hs,ht,?_⟩
    intro i x y
    simpa using (z i x y).trans (h (m i) (-x) y)
  · refine ⟨m.trans f,true,s,-t,hs,by simpa using ht,?_⟩
    intro i x y
    simpa using (z i x y).trans (h (m i) (-x) y)

lemma flipY (p : Reframing P (pack A B D E C F)) :
    Reframing P (pack E.flipY D.flipY B.flipY A.flipY C.flipY F.flipY) := by
  obtain ⟨f,b,s,t,hs,ht,h⟩ := p
  let m : Equiv.Perm (Fin 6) := (Equiv.swap 0 3).trans (Equiv.swap 1 2)
  have z (i : Fin 6) (x y : ℝ) :
      (pack E.flipY D.flipY B.flipY A.flipY C.flipY F.flipY i).Contains x y ↔
        (pack A B D E C F (m i)).Contains x (-y) := by
    rcases fin6_cases i with rfl|rfl|rfl|rfl|rfl|rfl <;> exact Square.flipY_mem _ _ _
  cases b
  · refine ⟨m.trans f,false,s,-t,hs,by simpa using ht,?_⟩
    intro i x y
    simpa using (z i x y).trans (h (m i) x (-y))
  · refine ⟨m.trans f,true,-s,t,by simpa using hs,ht,?_⟩
    intro i x y
    simpa using (z i x y).trans (h (m i) x (-y))

lemma swap (p : Reframing P (pack A B D E C F)) :
    Reframing P (pack A.swap E.swap D.swap B.swap C.swap F.swap) := by
  obtain ⟨f,b,s,t,hs,ht,h⟩ := p
  let m : Equiv.Perm (Fin 6) := Equiv.swap 1 3
  refine ⟨m.trans f,!b,s,t,hs,ht,?_⟩
  intro i x y
  have z : (pack A.swap E.swap D.swap B.swap C.swap F.swap i).Contains x y ↔
      (pack A B D E C F (m i)).Contains y x := by
    rcases fin6_cases i with rfl|rfl|rfl|rfl|rfl|rfl <;> exact Square.swap_mem _ _ _
  cases b <;> exact z.trans (h (m i) y x)
end Reframing
end SixCover
