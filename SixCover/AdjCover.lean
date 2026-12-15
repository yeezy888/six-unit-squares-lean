import SixCover.AdjSegment

/-! Finite interval covers. The proof uses only extrema and the order on the reals. -/
noncomputable section
namespace SixCover.Seg

variable {a b : ℝ}

private theorem open_cover (n : ℕ) (fs : List (ℝ → Prop))
    (hn : fs.length ≤ n) (hc : ∀ f ∈ fs, IsClosed {x | f x})
    (z : ℝ) (hz : a ≤ z)
    (cov : ∀ x, z < x → x ≤ b → ∃ f ∈ fs, f x) :
    b-z ≤ (fs.map (fun f => len f a b)).sum := by
  classical
  induction n generalizing fs z with
  | zero =>
    have h : fs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
    subst fs
    simp only [List.map_nil, List.sum_nil]
    by_contra! ht
    obtain ⟨_,hm,_⟩ := cov b (by linarith) le_rfl
    simp at hm
  | succ n ih =>
    let L (f : ℝ → Prop) := len f a b
    change b-z ≤ (fs.map L).sum
    by_contra! ht
    have hp : 0 ≤ (fs.map L).sum := by
      apply List.sum_nonneg
      intro w hw
      obtain ⟨f,_,rfl⟩ := List.mem_map.mp hw
      exact nonneg f a b
    obtain ⟨t,hzt,htb⟩ := exists_between (show z < b-(fs.map L).sum by linarith)
    have tb : t ≤ b := by linarith
    obtain ⟨f,hf,hft⟩ := cov t hzt tb
    obtain ⟨l,r,hl,hlr,_,_,_,he,hm⟩ := ends (hc f hf) ⟨t,hz.trans hzt.le,tb,hft⟩
    have hlt := (hm t (hz.trans hzt.le) tb hft).1
    have perm := List.perm_cons_erase hf
    have he' : (fs.map L).sum = len f a b + ((fs.erase f).map L).sum := by
      rw [(perm.map L).sum_eq]
      rfl
    have cov' : ∀ x, r < x → x ≤ b → ∃ g ∈ fs.erase f, g x := by
      intro x hxr hxb
      have htr := (hm t (hz.trans hzt.le) tb hft).2
      obtain ⟨g,hg,hgx⟩ := cov x (by linarith) hxb
      refine ⟨g,?_,hgx⟩
      rcases List.mem_cons.mp (perm.mem_iff.mp hg) with h | h
      · subst g
        exact False.elim (not_lt_of_ge (hm x (by linarith) hxb hgx).2 hxr)
      · exact h
    have hs := ih (fs.erase f) (by rw [List.length_erase_of_mem hf]; omega)
      (fun g hg => hc g (List.erase_subset hg)) r (hl.trans hlr) cov'
    change b-r ≤ ((fs.erase f).map L).sum at hs
    linarith only [hs, he', he, hlt, htb]

theorem cover (fs : List (ℝ → Prop)) (hc : ∀ f ∈ fs, IsClosed {x | f x})
    (cov : ∀ x, a ≤ x → x ≤ b → ∃ f ∈ fs, f x) :
    b-a ≤ (fs.map (fun f => len f a b)).sum :=
  open_cover fs.length fs le_rfl hc a le_rfl (fun x p q => cov x p.le q)

theorem cover2 {f g : ℝ → Prop}
    (hf : IsClosed {x | f x})
    (hg : IsClosed {x | g x})
    (cov : ∀ t, a ≤ t → t ≤ b → f t ∨ g t) :
    b-a ≤ len f a b + len g a b := by
  have hc : ∀ w ∈ [f,g], IsClosed {x | w x} := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    intro w hw
    rcases hw with rfl | rfl <;> assumption
  have cu : ∀ t, a ≤ t → t ≤ b → ∃ w ∈ [f,g], w t := by
    intro t h₁ h₂
    rcases cov t h₁ h₂ with ht | ht
    · exact ⟨f, by simp, ht⟩
    · exact ⟨g, by simp, ht⟩
  simpa only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero, add_assoc]
    using cover _ hc cu

theorem cover3 {f g h : ℝ → Prop}
    (hf : IsClosed {x | f x})
    (hg : IsClosed {x | g x})
    (hh : IsClosed {x | h x})
    (cov : ∀ t, a ≤ t → t ≤ b → f t ∨ g t ∨ h t) :
    b-a ≤ len f a b + len g a b + len h a b := by
  have hc : ∀ w ∈ [f,g,h], IsClosed {x | w x} := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    intro w hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have cu : ∀ t, a ≤ t → t ≤ b → ∃ w ∈ [f,g,h], w t := by
    intro t h₁ h₂
    rcases cov t h₁ h₂ with ht | ht | ht
    · exact ⟨f, by simp, ht⟩
    · exact ⟨g, by simp, ht⟩
    · exact ⟨h, by simp, ht⟩
  simpa only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero, add_assoc]
    using cover _ hc cu

theorem cover4 {f g h i : ℝ → Prop}
    (hf : IsClosed {x | f x})
    (hg : IsClosed {x | g x})
    (hh : IsClosed {x | h x})
    (hi : IsClosed {x | i x})
    (cov : ∀ t, a ≤ t → t ≤ b → f t ∨ g t ∨ h t ∨ i t) :
    b-a ≤ len f a b + len g a b + len h a b + len i a b := by
  have hc : ∀ w ∈ [f,g,h,i], IsClosed {x | w x} := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    intro w hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  have cu : ∀ t, a ≤ t → t ≤ b → ∃ w ∈ [f,g,h,i], w t := by
    intro t h₁ h₂
    rcases cov t h₁ h₂ with ht | ht | ht | ht
    · exact ⟨f, by simp, ht⟩
    · exact ⟨g, by simp, ht⟩
    · exact ⟨h, by simp, ht⟩
    · exact ⟨i, by simp, ht⟩
  simpa only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero, add_assoc]
    using cover _ hc cu

theorem cover5 {f g h i j : ℝ → Prop}
    (hf : IsClosed {x | f x})
    (hg : IsClosed {x | g x})
    (hh : IsClosed {x | h x})
    (hi : IsClosed {x | i x})
    (hj : IsClosed {x | j x})
    (cov : ∀ t, a ≤ t → t ≤ b → f t ∨ g t ∨ h t ∨ i t ∨ j t) :
    b-a ≤ len f a b + len g a b + len h a b + len i a b + len j a b := by
  have hc : ∀ w ∈ [f,g,h,i,j], IsClosed {x | w x} := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    intro w hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> assumption
  have cu : ∀ t, a ≤ t → t ≤ b → ∃ w ∈ [f,g,h,i,j], w t := by
    intro t h₁ h₂
    rcases cov t h₁ h₂ with ht | ht | ht | ht | ht
    · exact ⟨f, by simp, ht⟩
    · exact ⟨g, by simp, ht⟩
    · exact ⟨h, by simp, ht⟩
    · exact ⟨i, by simp, ht⟩
    · exact ⟨j, by simp, ht⟩
  simpa only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero, add_assoc]
    using cover _ hc cu

theorem cover6 {f g h i j k : ℝ → Prop}
    (hf : IsClosed {x | f x})
    (hg : IsClosed {x | g x})
    (hh : IsClosed {x | h x})
    (hi : IsClosed {x | i x})
    (hj : IsClosed {x | j x})
    (hk : IsClosed {x | k x})
    (cov : ∀ t, a ≤ t → t ≤ b → f t ∨ g t ∨ h t ∨ i t ∨ j t ∨ k t) :
    b-a ≤ len f a b + len g a b + len h a b + len i a b + len j a b + len k a b := by
  have hc : ∀ w ∈ [f,g,h,i,j,k], IsClosed {x | w x} := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    intro w hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have cu : ∀ t, a ≤ t → t ≤ b → ∃ w ∈ [f,g,h,i,j,k], w t := by
    intro t h₁ h₂
    rcases cov t h₁ h₂ with ht | ht | ht | ht | ht | ht
    · exact ⟨f, by simp, ht⟩
    · exact ⟨g, by simp, ht⟩
    · exact ⟨h, by simp, ht⟩
    · exact ⟨i, by simp, ht⟩
    · exact ⟨j, by simp, ht⟩
    · exact ⟨k, by simp, ht⟩
  simpa only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero, add_assoc]
    using cover _ hc cu

end SixCover.Seg
