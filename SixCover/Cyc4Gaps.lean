import SixCover.Cyc4Base

/-! A residual square can meet at most one open gap. -/
noncomputable section
namespace SixCover.Cyc4
variable {C F Q R : Square} {i j k l : Leg} {a b x : ℝ}

def Hit (Q : Square) (i j : Leg) : Prop :=
  ∃ t, i.e < t ∧ t < j.d ∧ Q.Contains t (-1)
def Ends (Q : Square) (i j : Leg) : Prop :=
  Q.Contains i.e (-1) ∧ Q.Contains j.d (-1)

theorem Gap.hit (h : Gap Q R i j) (hg : i.e < j.d) : Hit Q i j ∨ Hit R i j := by
  obtain ⟨t,ht,ht'⟩ := exists_between hg
  exact (h t ht ht').imp (fun a => ⟨t,ht,ht',a⟩) (fun b => ⟨t,ht,ht',b⟩)

theorem Gap.ends (h : Gap Q R i j) (hg : i.e < j.d) (hR : ¬ Hit R i j) : Ends Q i j := by
  have hh : ∀ t, i.e < t → t < j.d → Q.Contains t (-1) :=
    fun t ht ht' => (h t ht ht').resolve_right (fun s => hR ⟨t,ht,ht',s⟩)
  have cl := extend (Seg.closedH Q (-1)) hg hh
  exact ⟨cl _ le_rfl hg.le,cl _ hg.le le_rfl⟩

theorem Gap.swap (h : Gap Q R i j) : Gap R Q i j := fun t u v => (h t u v).symm

theorem Gap.upper (h : Gap Q R i j) (hg : i.e < j.d) :
    Q.Contains j.d (-1) ∨ R.Contains j.d (-1) :=
  extend (f := fun x => Q.Contains x (-1) ∨ R.Contains x (-1))
    ((Seg.closedH Q (-1)).union (Seg.closedH R (-1))) hg h _ hg.le le_rfl

theorem Hit.opp (hw : Q.w < 1) (hb : Hit Q i j) : ¬ Hit (rot (rot Q)) k l := by
  obtain ⟨t,_,_,ht⟩ := hb
  rintro ⟨s,_,_,hs⟩
  simp only [rot,Square.flipY_mem,Square.swap_mem,neg_neg] at hs
  nlinarith only [distance hw ht hs,sq_nonneg (t - -s)]

theorem high (hw : Q.w < 1) (hb : Q.Contains a (-1)) (ht : Q.Contains b x) :
    x < 0.415 := by
  by_contra! hn
  nlinarith only [distance hw hb ht,sq_nonneg (a-b),hn,sq_nonneg (x-0.415)]

theorem across (hw : Q.w < 1) (hr : Q.Contains 1 a) (ht : Q.Contains 0 b) :
    a-b < 1 := by
  by_contra! hn
  nlinarith only [distance hw hr ht,hn,sq_nonneg (a-b-1)]

/-- Estimate the projection loss relative to the larger axis coefficient. -/
theorem loss {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) (hcs : c^2+s^2 = 1) (hd : s ≤ c) :
    1 - c ≤ 5/12 * s := by
  have hsm : s < 0.71 := by
    nlinarith only [hc,hs,hcs,mul_nonneg (sub_nonneg.mpr hd) (add_nonneg hc hs)]
  have hb := mul_nonneg hs (sub_nonneg.mpr hsm.le)
  by_contra! hn
  nlinarith only [hcs,hb,hs,mul_pos (sub_pos.mpr hn) (by linarith only [hc,hn] : 0 < 1+c-5/12*s)]

theorem two_points (hw : Q.w < 1) (h₁ : Q.Contains i.e (-1))
    (h₂ : Q.Contains 1 b) (hb : 0 ≤ b) (hi : i.d < 0.415) :
    ¬ Q.Contains 0 (-i.x) := by
  intro hp
  rcases le_total Q.s Q.c with hs|hc
  · have hp' : Q.c+Q.s*(b+i.x) < 1 := by
      linarith only [(Projection.widths hw h₂ hp).1]
    have hl := loss Q.hc Q.hs Q.hcs hs
    linarith only [hp',hl,mul_nonneg Q.hs (show 0 ≤ b+i.x-5/12 by linarith [i.far hi])]
  · have hp' : Q.c*(1-i.e)+Q.s*(1+b) < 1 := by
      linarith only [(Projection.widths hw h₂ h₁).1]
    have hl := loss Q.hs Q.hc (by rw [add_comm,Q.hcs]) hc
    linarith only [hp',hl,mul_nonneg Q.hs hb,
      mul_nonneg Q.hc (show 0 ≤ 1-i.e-5/12 by linarith [i.es])]

namespace Net
variable (p : Net C F i j k l)
include p

theorem center_unique (hb : Hit C i j) : ¬ Hit (rot C) j k := by
  obtain ⟨t,ht,_,hm⟩ := hb
  rintro ⟨s,hs,_,hn⟩
  simp only [rot,Square.flipY_mem,Square.swap_mem,neg_neg] at hn
  have hh := Chords.triangle p.c p.o hm hn
  have hp : 0 < t*s := mul_pos (i.en.trans_lt ht) (j.en.trans_lt hs)
  have h : |t*s+1| / 2 < 1/2 := by simpa using hh
  linarith only [h,le_abs_self (t*s+1),hp]


theorem free_unique (hb : Hit F i j) : ¬ Hit (rot F) j k := by
  rintro ⟨b,hb₀,hb₁,hbF⟩
  have hright : Hit (rot F) j k := ⟨b,hb₀,hb₁,hbF⟩
  have hgap : j.e < k.d := hb₀.trans hb₁
  simp only [rot,Square.flipY_mem,Square.swap_mem,neg_neg] at hbF
  obtain ⟨a,ha₀,ha₁,haF⟩ := hb
  have hupper : ¬ Hit (rot C) j k → k.d < 0.415 := by
    intro h
    have htop := (p.r.swap.ends hgap h).2
    simp only [rot,Square.flipY_mem,Square.swap_mem,neg_neg] at htop
    exact high p.f haF htop
  have h3 : k.d < 0.415 → C.Contains 0 k.x := by
    intro hk
    exact p.p3.resolve_right (fun h => by linarith [high p.f haF h,k.far hk])
  have hno : ¬ Hit C i j := by
    intro h
    have hk := hupper (p.center_unique h)
    obtain ⟨t,_,_,ht⟩ := h
    linarith [high p.c ht (h3 hk),k.far hk]
  have hlow := (p.b.swap.ends (ha₀.trans ha₁) hno).1
  have hi : i.d < 0.415 := by
    rcases le_or_gt i.d l.e with h|h
    · exact h.trans_lt l.es
    have hleft := (p.s.ends h (Hit.opp p.f hright)).2
    simp only [rot,Square.flipY_mem,Square.swap_mem,neg_neg] at hleft
    have hn : ¬ Hit (rot C) j k := by
      rintro ⟨s,_,_,hs⟩
      simp only [rot,Square.flipY_mem,Square.swap_mem,neg_neg] at hs
      nlinarith only [distance p.c hleft hs,sq_nonneg (-i.d-s)]
    have hk := hupper hn
    have hh := distance p.c hleft (h3 hk)
    by_contra! hh'
    have hd : 1 < i.d + k.x := by linarith [k.far hk]
    nlinarith only [hh,hd,sq_nonneg (i.d+k.x-1)]
  have h1 := p.p1.resolve_right (two_points p.f hlow hbF (j.en.trans hb₀.le) hi)
  have hk : k.d < 0.415 := by
    have hh := p.r.upper hgap
    simp only [rot,Square.flipY_mem,Square.swap_mem,neg_neg] at hh
    rcases hh with hc|hf
    · linarith [across p.c hc h1,i.far hi]
    · exact high p.f haF hf
  have hd : 1.46 < i.x + k.x := by linarith [i.far hi,k.far hk]
  nlinarith only [distance p.c h1 (h3 hk),hd,sq_nonneg (i.x+k.x-1.46)]

end Net
end SixCover.Cyc4
