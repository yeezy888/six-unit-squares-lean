import SixCover.Frame

/-! Symmetries of individual closed squares and of a selected six-square cover. -/
noncomputable section
namespace SixCover
namespace Square

def flipX (Q : Square) : Square :=
  ⟨Q.s,Q.c,Q.b,Q.a,Q.w,Q.hs,Q.hc,by rw [add_comm,Q.hcs],Q.hw⟩
def flipY (Q : Square) : Square :=
  ⟨Q.s,Q.c,-Q.b-Q.w,-Q.a-Q.w,Q.w,Q.hs,Q.hc,by rw [add_comm,Q.hcs],Q.hw⟩
def swap (Q : Square) : Square :=
  ⟨Q.s,Q.c,Q.a,-Q.b-Q.w,Q.w,Q.hs,Q.hc,by rw [add_comm,Q.hcs],Q.hw⟩

variable (Q : Square) (x y : ℝ)
@[simp] theorem flipX_w : Q.flipX.w = Q.w := rfl
@[simp] theorem flipY_w : Q.flipY.w = Q.w := rfl
@[simp] theorem swap_w : Q.swap.w = Q.w := rfl
@[simp] theorem flipX_mem : Q.flipX.Contains x y ↔ Q.Contains (-x) y := by
  simp only [Contains,Inside,flipX]
  constructor <;> rintro ⟨u,v,w,z⟩ <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith

@[simp] theorem flipY_mem : Q.flipY.Contains x y ↔ Q.Contains x (-y) := by
  simp only [Contains,Inside,flipY]
  constructor <;> rintro ⟨u,v,w,z⟩ <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith

@[simp] theorem swap_mem : Q.swap.Contains x y ↔ Q.Contains y x := by
  simp only [Contains,Inside,swap]
  constructor <;> rintro ⟨u,v,w,z⟩ <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith
end Square

variable {A B D E C F : Square}

namespace Frame
theorem flipX (p : Frame A B D E C F) :
    Frame B.flipX A.flipX E.flipX D.flipX C.flipX F.flipX := by
  refine ⟨p.b,p.a,p.e,p.d,p.c,p.f,by simpa using p.br,by simpa using p.bl,
    by simpa using p.tl,by simpa using p.tr,by simpa using p.center,?_⟩
  intro x y h₁ h₂ h₃ h₄
  simp only [Square.flipX_mem]
  exact (p.cover (-x) y (by linarith) (by linarith) h₃ h₄).elim
    (fun h => .inr (.inl h)) (fun t => t.elim Or.inl
    (fun u => .inr (.inr (u.elim (fun h => .inr (.inl h))
    (fun z => z.elim Or.inl (fun h => .inr (.inr h)))))))

theorem flipY (p : Frame A B D E C F) :
    Frame E.flipY D.flipY B.flipY A.flipY C.flipY F.flipY := by
  refine ⟨p.e,p.d,p.b,p.a,p.c,p.f,by simpa using p.tl,by simpa using p.tr,
    by simpa using p.br,by simpa using p.bl,by simpa using p.center,?_⟩
  intro x y h₁ h₂ h₃ h₄
  simp only [Square.flipY_mem]
  have h := p.cover x (-y) h₁ h₂ (by linarith) (by linarith)
  tauto

theorem swap (p : Frame A B D E C F) :
    Frame A.swap E.swap D.swap B.swap C.swap F.swap := by
  refine ⟨p.a,p.e,p.d,p.b,p.c,p.f,by simpa using p.bl,by simpa using p.tl,
    by simpa using p.tr,by simpa using p.br,by simpa using p.center,?_⟩
  intro x y h₁ h₂ h₃ h₄
  simp only [Square.swap_mem]
  have h := p.cover y x h₃ h₄ h₁ h₂
  tauto
end Frame
end SixCover
