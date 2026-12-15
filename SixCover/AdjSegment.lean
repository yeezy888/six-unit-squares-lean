import SixCover.Scaling

/-! Extremal points of a closed slice and finite interval covering inequalities. -/

noncomputable section
namespace SixCover.Seg

variable {f g : ℝ → Prop} {a b : ℝ}

/-- Length of the convex hull of a slice restricted to [a,b].
    The empty slice has length zero. -/
def len (f : ℝ → Prop) (a b : ℝ) : ℝ :=
  let S := Set.Icc a b ∩ {x | f x}
  sSup S - sInf S

theorem closedH (Q : Square) (y : ℝ) : IsClosed {x | Q.Contains x y} := by
  have f : Continuous (fun x => Q.c*x+Q.s*y) :=
    (continuous_const.mul continuous_id).add continuous_const
  have g : Continuous (fun x => -Q.s*x+Q.c*y) :=
    (continuous_const.mul continuous_id).add continuous_const
  exact (isClosed_le continuous_const f).inter ((isClosed_le f continuous_const).inter
    ((isClosed_le continuous_const g).inter (isClosed_le g continuous_const)))

theorem closedV (Q : Square) (x : ℝ) : IsClosed {y | Q.Contains x y} := by
  have f : Continuous (fun y => Q.c*x+Q.s*y) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have g : Continuous (fun y => -Q.s*x+Q.c*y) :=
    continuous_const.add (continuous_const.mul continuous_id)
  exact (isClosed_le continuous_const f).inter ((isClosed_le f continuous_const).inter
    ((isClosed_le continuous_const g).inter (isClosed_le g continuous_const)))

theorem ends (hc : IsClosed {x | f x}) (hne : ∃ x, a ≤ x ∧ x ≤ b ∧ f x) :
    ∃ l r, a ≤ l ∧ l ≤ r ∧ r ≤ b ∧ f l ∧ f r ∧ len f a b = r-l ∧
      ∀ x, a ≤ x → x ≤ b → f x → l ≤ x ∧ x ≤ r := by
  let S := Set.Icc a b ∩ {x | f x}
  have compact : IsCompact S := isCompact_Icc.inter_right hc
  obtain ⟨z,za,zb,zf⟩ := hne
  have ne : S.Nonempty := ⟨z,⟨za,zb⟩,zf⟩
  obtain ⟨l,hl,hmin⟩ := compact.exists_isMinOn ne continuous_id.continuousOn
  obtain ⟨r,hr,hmax⟩ := compact.exists_isMaxOn ne continuous_id.continuousOn
  have min' : ∀ x ∈ S, l ≤ x := fun _ hx => hmin hx
  have max' : ∀ x ∈ S, x ≤ r := fun _ hx => hmax hx
  have lower : sInf S = l := IsLeast.csInf_eq ⟨hl, fun _ h => min' _ h⟩
  have upper : sSup S = r := IsGreatest.csSup_eq ⟨hr, fun _ h => max' _ h⟩
  refine ⟨l,r,hl.1.1,min' r hr,hr.1.2,hl.2,hr.2,?_,?_⟩
  · change sSup S - sInf S = r-l
    rw [upper,lower]
  · intro x h₁ h₂ h₃
    have hx : x ∈ S := ⟨⟨h₁,h₂⟩,h₃⟩
    exact ⟨min' x hx, max' x hx⟩

theorem empty (he : ∀ x, a ≤ x → x ≤ b → ¬ f x) : len f a b = 0 := by
  have h : Set.Icc a b ∩ {x | f x} = ∅ := by
    ext x
    exact iff_of_false (fun hh => he x hh.1.1 hh.1.2 hh.2) (by simp)
  simp [len,h]

theorem nonneg (f : ℝ → Prop) (a b : ℝ) : 0 ≤ len f a b := by
  by_cases h : ∃ x, a ≤ x ∧ x ≤ b ∧ f x
  · obtain ⟨x,hx,hx',hf⟩ := h
    let S := Set.Icc a b ∩ {x | f x}
    have t : x ∈ S := ⟨⟨hx,hx'⟩,hf⟩
    have lo : BddBelow S := ⟨a,fun _ hh => hh.1.1⟩
    have hi : BddAbove S := ⟨b,fun _ hh => hh.1.2⟩
    exact sub_nonneg.mpr ((csInf_le lo t).trans (le_csSup hi t))
  · push Not at h
    exact (empty h).ge

theorem start (hc : IsClosed {x | f x}) (hab : a ≤ b) (ha : f a) :
    a+len f a b ≤ b ∧ f (a+len f a b) ∧
      ∀ x, a ≤ x → x ≤ b → f x → x ≤ a+len f a b := by
  obtain ⟨l,r,h₁,_,h₂,_,hr,hlen,h⟩ := ends hc ⟨a,le_rfl,hab,ha⟩
  have he : a+len f a b = r := by linarith [(h a le_rfl hab ha).1]
  rw [he]
  exact ⟨h₂,hr,fun x s t u => (h x s t u).2⟩

theorem finish (hc : IsClosed {x | f x}) (hab : a ≤ b) (hb : f b) :
    a ≤ b-len f a b ∧ f (b-len f a b) ∧
      ∀ x, a ≤ x → x ≤ b → f x → b-len f a b ≤ x := by
  obtain ⟨l,r,h₁,_,h₂,hl,_,hlen,h⟩ := ends hc ⟨b,hab,le_rfl,hb⟩
  have he : b-len f a b = l := by linarith [(h b hab le_rfl hb).2]
  rw [he]
  exact ⟨h₁,hl,fun x s t u => (h x s t u).1⟩

end SixCover.Seg
