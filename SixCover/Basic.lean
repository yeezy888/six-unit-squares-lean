import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

/-! Necessary scalar inequalities for the five-point lemma in section 7. -/

noncomputable section
namespace SixCover

def N (t : ℝ) : ℝ := 2*t/(1+t)
def g (t : ℝ) : ℝ := (1-t)/(1+t)
def q (t : ℝ) : ℝ := t/(2-t)
def lam (t : ℝ) : ℝ := 2*t/(1-t^2)
def K (t : ℝ) : ℝ := t^2/(1-2*t^2)
def E (t : ℝ) : ℝ := 2 * K t ^ 2 / (1 - K t ^ 2)
def H (t : ℝ) : ℝ := (1-t^2)/(2*t)
def D (x y : ℝ) : ℝ := N x + lam x * N y
def Y (x y : ℝ) : ℝ := 2*x*y*(1-x-y)/((x-y)*(1+x*y))

structure Params (x y m l e : ℝ) : Prop where
  x0 : 0 < x
  x1 : x < 1
  y0 : 0 < y
  y1 : y < 0.262
  xy : y < x
  sum : x + y < 1
  cap1 : y * (1 - 2*x^2) < x^2
  cap2 : y * (6*x - 1 - x^2) < (1-x)^2
  m0 : 0 ≤ m
  m1 : m ≤ 1
  e0 : 0 ≤ e
  e1 : e < 0.415
  ee : (1+e)^2 = 1 + m^2
  el : e ≤ m^2 / 2
  l0 : 0 < l
  l1 : l ≤ 1
  chord : l < x + e
  area : (l+1-x)*(1-y) < 1
  diag : 1-x + m*(1-y) < 1+e
  left : l < 1-y → l + m*(1-y) < 1+e
  ylo : 0 < Y x y
  yhi : Y x y < 0.415
  diam : l < x + 0.415 - H x * Y x y
  gap : D x y - q l - K y < 0.415
  tri : D x y - q l - K y < (e+y+E y)/(1-e-y-E y)
  den : 0 < 1-e-y-E y

structure Plus (x y m l e : ℝ) : Prop where
  p1 : 1-y + m*(1-x) < 1+e
  p2 : l + m*(1-y) < 1+e
  p3 : l < x + e - (H x + m) * Y x y

structure Minus (x y m l e : ℝ) : Prop where
  n1 : m*(1-y) - e + (H x - m)*Y x y < x
  n2 : m*l < e+y
  n3 : m*(l + 1-x + H x * Y x y) + Y x y < 1+e
  n4 : l < x + e - (H x - m) * Y x y

end SixCover
