import SixCover.Scaling
import SixCover.Domain

/-! Changing the intersection of the two supporting lines within the centre square. -/
noncomputable section
namespace SixCover
namespace Intersection

variable {h β x y u v X₀ Y₀ α Δ : ℝ}

theorem segment {C : Square} (h₀ : C.Contains X₀ Y₀) (h₁ : C.Contains 0 (1-h))
    (ha : 0 ≤ α) (ha' : α ≤ 1) :
    C.Contains ((1-α)*X₀) ((1-α)*Y₀+α*(1-h)) := by
  unfold Square.Contains Inside at *
  obtain ⟨a,b,c,d⟩ := h₀
  obtain ⟨e,f,g,k⟩ := h₁
  have ha₀ := sub_nonneg.mpr ha'
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left a ha₀, mul_le_mul_of_nonneg_left e ha]
  · linarith only [mul_le_mul_of_nonneg_left b ha₀, mul_le_mul_of_nonneg_left f ha]
  · linarith only [mul_le_mul_of_nonneg_left c ha₀, mul_le_mul_of_nonneg_left g ha]
  · linarith only [mul_le_mul_of_nonneg_left d ha₀, mul_le_mul_of_nonneg_left k ha]

private theorem H_antitone (hb : 0 < β) (hbx : β ≤ x) : H x ≤ H β := by
  have hx := hb.trans_le hbx
  unfold H
  rw [div_le_div_iff₀ (by positivity : 0 < 2*x) (by positivity : 0 < 2*β)]
  linarith only [mul_nonneg (sub_nonneg.mpr hbx) (show 0 ≤ 1+β*x by positivity)]

private theorem choice_unique {x' : ℝ} (hx : 0 < x) (hx' : 0 < x') (hv : 0 < v)
    (hu : u = 1-x+H x*v) (hu' : u = 1-x'+H x'*v) : x' = x := by
  rcases le_total x x' with h|h
  · linarith only [h, hu, hu', mul_le_mul_of_nonneg_right (H_antitone hx h) hv.le]
  · linarith only [h, hu, hu', mul_le_mul_of_nonneg_right (H_antitone hx' h) hv.le]

/-- The continuous extension at t = 1 has value zero. -/
theorem choice (hb : 0 < β) (hb' : β < 1) (hv : 0 < v)
    (hu : 0 < u) (hi : u ≤ 1-β+H β*v) :
    ∃ x : ℝ, β ≤ x ∧ x < 1 ∧ u = 1-x+H x*v ∧
      ∀ x' : ℝ, 0 < x' → u = 1-x'+H x'*v → x' = x := by
  let f (t : ℝ) := 1-t+H t*v
  have hc : ContinuousOn (fun t : ℝ => t) (Set.Icc β 1) := continuousOn_id
  have hd : ContinuousOn H (Set.Icc β 1) := by
    unfold H
    apply ContinuousOn.div (continuousOn_const.sub (hc.pow 2)) (continuousOn_const.mul hc)
    intro t ht
    have ht₀ := hb.trans_le ht.1
    change 2*t ≠ 0
    positivity
  have hf : ContinuousOn f (Set.Icc β 1) :=
    (continuousOn_const.sub hc).add (hd.mul continuousOn_const)
  have hf1 : f 1 = 0 := by norm_num [f,H]
  have hI : u ∈ Set.Icc (f 1) (f β) := ⟨by linarith, hi⟩
  obtain ⟨x, hx, hxu⟩ := intermediate_value_Icc' hb'.le hf hI
  have hx' : x < 1 := by
    apply lt_of_le_of_ne hx.2
    intro he
    rw [he, hf1] at hxu
    linarith
  refine ⟨x, hx.1, hx', hxu.symm, ?_⟩
  intro x' hp he
  exact choice_unique (hb.trans_le hx.1) hp hv hxu.symm he

private theorem line_equiv (hx : 0 < x) (hx' : x < 1) :
    u = 1-x+H x*v ↔ v = lam x*(u-1+x) := by
  have hd : 0 < 1-x^2 := by nlinarith
  unfold H lam
  constructor
  · intro h
    field_simp at *
    linarith only [h]
  · intro h
    field_simp at *
    linarith only [h]

theorem comparison (hh : 0 < h) (hhx : h < x) (hx : x < 1) (hu : u < 1)
    (h₀ : v = lam x*(u-1+x)) (h₁ : v = lam h*(u-h)) : N h < delta x := by
  have hx₀ := hh.trans hhx
  have hd : 0 < 1-h^2 := by nlinarith
  have xd : 0 < 1-x^2 := by nlinarith
  have hs : lam h < lam x := by
    unfold lam
    rw [div_lt_div_iff₀ hd xd]
    linarith only [mul_pos (sub_pos.mpr hhx) (show 0 < 1+h*x by positivity)]
  have hN : N h = lam h*(1-h) := by
    unfold N lam
    field_simp
    ring
  have hD : delta x = lam x*x := by
    unfold delta lam
    ring
  rw [hN, hD]
  linarith only [h₀, h₁, mul_lt_mul_of_pos_right hs (sub_pos.mpr hu)]


private theorem move (hb : 0 < β) (hb' : β < 1) (hbx : β ≤ x) (hv : 0 < v)
    (hx : u = 1-x+H x*v) (ho : X₀ = 1-β+H β*Y₀)
    (hu' : u = (1-α)*X₀) (hv' : v = (1-α)*Y₀+α*(1-h)) :
    x-β ≤ α*(1-β+(1-h)/lam β) := by
  have hden : 0 < 1-β^2 := by nlinarith
  have hdiv : (1-h)/lam β = H β*(1-h) := by
    unfold H lam
    field_simp
  rw [hdiv]
  have h₁ := mul_le_mul_of_nonneg_right (H_antitone hb hbx) hv.le
  have h₂ := congrArg (fun z : ℝ => z*(1-α)) ho
  have h₃ := congrArg (fun z : ℝ => z*H β) hv'
  linarith only [h₁, h₂, h₃, hx, hu']

/-- Given the original point and the vertical point in the square, construct the
    new point, identify its unique parameter and bound the change. -/
theorem reparameterize {C : Square} (hh : 0 < h) (hh' : h < 2/5)
    (hhb : h < β) (hb' : β < 1) (hd : 0 ≤ Δ)
    (hx₀ : 0 < X₀) (hx₁ : X₀ < 1) (hy₀ : 0 < Y₀) (hy₁ : Y₀ < rho)
    (hline : Y₀ = lam β*(X₀-1+β)) (hshift : Y₀ = lam h*(X₀-h)-lam h*Δ)
    (h₀ : C.Contains X₀ Y₀) (h₁ : C.Contains 0 (1-h)) :
    let α := lam h*Δ/(1-h+h*lam h+lam h*Δ)
    let u := (1-α)*X₀
    let v := (1-α)*Y₀ + α*(1-h)
    0 ≤ α ∧ α < 1 ∧ 0 < u ∧ u ≤ X₀ ∧ Y₀ ≤ v ∧ C.Contains u v ∧
      v = lam h*(u-h) ∧
      ∃ x : ℝ, β ≤ x ∧ x < 1 ∧ u = 1-x+H x*v ∧
        (∀ x' : ℝ, 0 < x' → u = 1-x'+H x'*v → x' = x) ∧
        (Δ = 0 → x = β) ∧ N h < delta x ∧ C.Contains (X x h) (Y x h) ∧
        x-β ≤ α*(1-β+(1-h)/lam β) := by
  intro α u v
  have hb := hh.trans hhb
  have hpos : 0 < lam h := div_pos (by positivity) (by nlinarith)
  have dp : 0 < 1-h+h*lam h := add_pos (by linarith) (mul_pos hh hpos)
  have den := add_pos_of_pos_of_nonneg dp (mul_nonneg hpos.le hd)
  have ha : 0 ≤ α := div_nonneg (mul_nonneg hpos.le hd) den.le
  have ha' : α < 1 := (div_lt_iff₀ den).mpr (by linarith)
  have u₀ : 0 < u := mul_pos (sub_pos.mpr ha') hx₀
  have u₁ : u ≤ X₀ := by
    unfold u
    linarith only [mul_nonneg ha hx₀.le]
  have hrho : rho < 1-h := by
    unfold rho
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hh',
      sq_nonneg (Real.sqrt 2 - 1.5)]
  have v₁ : Y₀ ≤ v := by
    unfold v
    linarith only [mul_nonneg ha (sub_nonneg.mpr (hy₁.trans hrho).le)]
  have v₀ := hy₀.trans_le v₁
  have hv : v = lam h*(u-h) := by
    have hα : α*(1-h+h*lam h+lam h*Δ) = lam h*Δ := div_mul_cancel₀ _ den.ne'
    unfold v u
    linarith only [hα, congrArg (fun z : ℝ => (1-α)*z) hshift]
  have cuv : C.Contains u v := segment h₀ h₁ ha ha'.le
  refine ⟨ha, ha', u₀, u₁, v₁, cuv, hv, ?_⟩
  have ho := (line_equiv hb hb').mpr hline
  have hp : 0 < H β := div_pos (by nlinarith) (by positivity)
  have hi : u ≤ 1-β+H β*v := by
    linarith only [u₁, ho, mul_le_mul_of_nonneg_left v₁ hp.le]
  obtain ⟨x, hbx, hx', hx, huniq⟩ := choice hb hb' v₀ u₀ hi
  have hx₀' := hb.trans_le hbx
  have hs := (line_equiv hx₀' hx').mp hx
  have hcomp := comparison hh (hhb.trans_le hbx) hx' (u₁.trans_lt hx₁) hs hv
  have heq := cross_eq hx₀' hx' hh (hhb.trans_le hbx) hs hv
  refine ⟨x, hbx, hx', hx, huniq, ?_, hcomp, ?_, move hb hb' hbx v₀ hx ho rfl rfl⟩
  · intro hz
    symm
    apply huniq β hb
    have haz : α = 0 := by simp [α, hz]
    simpa [u, v, haz] using ho
  · change C.Contains (1-x+H x*Y x h) (Y x h)
    rw [← heq.1, ← heq.2]
    exact cuv

end Intersection
end SixCover
