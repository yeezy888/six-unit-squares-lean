import SixCover.Main

noncomputable section
namespace SixCover

def Free (A B D E : Square) (x y : ℝ) : Prop :=
  ¬ A.Contains x y ∧ ¬ B.Contains x y ∧ ¬ D.Contains x y ∧ ¬ E.Contains x y

structure Frame (A B D E C F : Square) : Prop where
  a : A.w < 1
  b : B.w < 1
  d : D.w < 1
  e : E.w < 1
  c : C.w < 1
  f : F.w < 1
  bl : A.Contains (-1) (-1)
  br : B.Contains 1 (-1)
  tr : D.Contains 1 1
  tl : E.Contains (-1) 1
  center : C.Contains 0 0
  cover : ∀ x y : ℝ, -1 ≤ x → x ≤ 1 → -1 ≤ y → y ≤ 1 →
    A.Contains x y ∨ B.Contains x y ∨ D.Contains x y ∨ E.Contains x y ∨ C.Contains x y ∨ F.Contains x y
end SixCover
