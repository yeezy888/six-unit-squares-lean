import SixCover.Reindex

/-! From an arbitrary indexed cover to the normalized incidence alternatives. -/
noncomputable section
namespace SixCover
open Cycle

theorem frame_reindexed {P : Family} {V : Owners} (hn : Normalized P) (hv : Selection P V) :
    ∃ C F : Square, Frame (P (V BL)) (P (V BR)) (P (V TR)) (P (V TL)) C F ∧
    Reframing P (pack (P (V BL)) (P (V BR)) (P (V TR)) (P (V TL)) C F) := by
  classical
  have hcard : (Finset.univ \ Finset.univ.image V).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_image_of_injective _ hv.different]
    simp [Index]
  obtain ⟨i,j,_,hij⟩ := Finset.card_eq_two.mp hcard
  have split (k : Fin 6) : (∃ l, V l = k) ∨ k = i ∨ k = j := by
    by_cases h : k ∈ Finset.univ.image V
    · obtain ⟨a,_,e⟩ := Finset.mem_image.mp h
      exact Or.inl ⟨a,e⟩
    · have g := Finset.mem_sdiff.mpr ⟨Finset.mem_univ k,h⟩
      rw [hij] at g
      exact Or.inr (by simpa only [Finset.mem_insert, Finset.mem_singleton] using g)
  let A := P (V BL)
  let B := P (V BR)
  let D := P (V TR)
  let E := P (V TL)
  have covers (x y : ℝ) (a : -1 ≤ x) (b : x ≤ 1) (c : -1 ≤ y) (d : y ≤ 1) :
      A.Contains x y ∨ B.Contains x y ∨ D.Contains x y ∨ E.Contains x y ∨
      (P i).Contains x y ∨ (P j).Contains x y := by
    obtain ⟨k,hk⟩ := hn.2 x y a b c d
    rcases split k with ⟨⟨s,t⟩,rfl⟩ | rfl | rfl
    · cases s <;> cases t
      · exact .inl hk
      · exact .inr (.inr (.inr (.inl hk)))
      · exact .inr (.inl hk)
      · exact .inr (.inr (.inl hk))
    · exact .inr (.inr (.inr (.inr (.inl hk))))
    · exact .inr (.inr (.inr (.inr (.inr hk))))
  have h := covers 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h' := (((h.resolve_left (hv.away BL)).resolve_left (hv.away BR)).resolve_left
    (hv.away TR)).resolve_left (hv.away TL)
  rcases h' with h|h
  · exact ⟨P i,P j,⟨hn.1 _,hn.1 _,hn.1 _,hn.1 _,hn.1 _,hn.1 _,hv.vertices BL,
      hv.vertices BR,hv.vertices TR,hv.vertices TL,h,covers⟩,Reframing.start split⟩
  · refine ⟨P j,P i,⟨hn.1 _,hn.1 _,hn.1 _,hn.1 _,hn.1 _,hn.1 _,hv.vertices BL,
      hv.vertices BR,hv.vertices TR,hv.vertices TL,h,?_⟩,(Reframing.start split).exchange⟩
    intro x y a b c d
    have t := covers x y a b c d
    exact Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right Or.symm))) t

theorem frame_exists {P : Family} {V : Owners} (hn : Normalized P) (hv : Selection P V) :
    ∃ C F : Square, Frame (P (V BL)) (P (V BR)) (P (V TR)) (P (V TL)) C F := by
  obtain ⟨C,F,p,_⟩ := frame_reindexed hn hv
  exact ⟨C,F,p⟩

variable {A B D E C F : Square}

def FourGoal : Prop := ∀ {A B D E C F : Square}, Frame A B D E C F →
  A.Contains 0 (-1) → B.Contains 1 0 → D.Contains 0 1 → E.Contains (-1) 0 → False

def AdjGoal : Prop := ∀ {A B D E C F : Square}, Frame A B D E C F →
  C.Contains (-1) 0 → F.Contains 0 (-1) → Free A B D E (-1) 0 → Free A B D E 0 (-1) →
  E.Contains 0 1 ∨ D.Contains 0 1 → B.Contains 1 0 ∨ D.Contains 1 0 → False

def OppGoal : Prop := ∀ {A B D E C F : Square}, Frame A B D E C F →
  C.Contains (-1) 0 → F.Contains 1 0 → Free A B D E (-1) 0 → Free A B D E 1 0 →
  E.Contains 0 1 ∨ D.Contains 0 1 → A.Contains 0 (-1) ∨ B.Contains 0 (-1) → False

namespace Front
def Fixed {A B D E C F : Square} (_p : Frame A B D E C F) (x y : ℝ) :=
  A.Contains x y ∨ B.Contains x y ∨ D.Contains x y ∨ E.Contains x y

variable (p : Frame A B D E C F)
include p

lemma one {x y : ℝ} (h : Free A B D E x y) (a : -1 ≤ x) (b : x ≤ 1)
    (c : -1 ≤ y) (d : y ≤ 1) : C.Contains x y ∨ F.Contains x y :=
  ((((p.cover x y a b c d).resolve_left h.1).resolve_left h.2.1).resolve_left
    h.2.2.1).resolve_left h.2.2.2

lemma top (h : Fixed p 0 1) : E.Contains 0 1 ∨ D.Contains 0 1 := by
  rcases h with h|h|h|h
  · linarith only [distance p.a h p.bl]
  · linarith only [distance p.b h p.br]
  · exact .inr h
  · exact .inl h

lemma right (h : Fixed p 1 0) : B.Contains 1 0 ∨ D.Contains 1 0 := by
  rcases h with h|h|h|h
  · linarith only [distance p.a h p.bl]
  · exact .inl h
  · exact .inr h
  · linarith only [distance p.e h p.tl]

lemma bottom (h : Fixed p 0 (-1)) : A.Contains 0 (-1) ∨ B.Contains 0 (-1) := by
  rcases h with h|h|h|h
  · exact .inl h
  · exact .inr h
  · linarith only [distance p.d h p.tr]
  · linarith only [distance p.e h p.tl]

lemma left (h : Fixed p (-1) 0) : A.Contains (-1) 0 ∨ E.Contains (-1) 0 := by
  rcases h with h|h|h|h
  · exact .inl h
  · linarith only [distance p.b h p.br]
  · linarith only [distance p.d h p.tr]
  · exact .inr h


lemma adj (r : AdjGoal) (hl : Free A B D E (-1) 0) (hb : Free A B D E 0 (-1))
    (ht : Fixed p 0 1) (hr : Fixed p 1 0) : False := by
  have L := one p hl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have B := one p hb (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := top p ht
  have g := right p hr
  rcases L with hc | hf
  · exact r p hc (B.resolve_left (fun x => by linarith only [distance p.c hc x])) hl hb h g
  · have hc := B.resolve_right (fun x => by linarith only [distance p.f hf x])
    apply r p.swap (by simpa using hc) (by simpa using hf)
    · simp only [Free,Square.swap_mem]; exact ⟨hb.1,hb.2.2.2,hb.2.2.1,hb.2.1⟩
    · simp only [Free,Square.swap_mem]; exact ⟨hl.1,hl.2.2.2,hl.2.2.1,hl.2.1⟩
    · simpa using g
    · simpa using h

lemma opp (r : OppGoal) (hl : Free A B D E (-1) 0) (hr : Free A B D E 1 0)
    (ht : Fixed p 0 1) (hb : Fixed p 0 (-1)) : False := by
  have L := one p hl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have R := one p hr (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := top p ht
  have g := bottom p hb
  rcases L with hc | hf
  · exact r p hc (R.resolve_left (fun x => by linarith only [distance p.c hc x])) hl hr h g
  · have hc := R.resolve_right (fun x => by linarith only [distance p.f hf x])
    apply r p.flipX (by simpa using hc) (by simpa using hf)
    · simp only [Free,Square.flipX_mem,neg_neg]; exact ⟨hr.2.1,hr.1,hr.2.2.2,hr.2.2.1⟩
    · simp only [Free,Square.flipX_mem]; exact ⟨hl.2.1,hl.1,hl.2.2.2,hl.2.2.1⟩
    · simpa using h.symm
    · simpa using g.symm

end Front

open Front

variable {P : Family} {V : Owners}

lemma free_iff_missing {i : Index} :
    Free (P (V BL)) (P (V BR)) (P (V TR)) (P (V TL)) (mid i).1 (mid i).2 ↔ i ∈ Missing P V := by
  classical
  simp only [Missing,Finset.mem_sdiff,Finset.mem_univ,true_and,marked,Finset.mem_filter,
    owned, Holds,not_exists]
  constructor
  · intro h
    rintro ⟨u,v⟩
    cases u <;> cases v
    · exact h.1
    · exact h.2.2.2
    · exact h.2.1
    · exact h.2.2.1
  · intro h
    exact ⟨h BL,h BR,h TR,h TL⟩

lemma fixed_iff (p : Frame (P (V BL)) (P (V BR)) (P (V TR)) (P (V TL)) C F) (i : Index) :
    Fixed p (mid i).1 (mid i).2 ↔ i ∉ Missing P V := by
  rw [← free_iff_missing]
  simp only [Fixed,Free,not_and_or,not_not]

theorem cyclic_reduce (r : FourGoal) (hn : Normalized P) (hv : Selection P V)
    (h : Forward P V ∨ Reverse P V) : False := by
  obtain ⟨C,F,p⟩ := frame_exists hn hv
  rcases h with ⟨a,b,c,d⟩|⟨a,b,c,d⟩
  · exact r p a b c d
  · exact r p.swap (by rw [Square.swap_mem]; exact a) (by rw [Square.swap_mem]; exact b)
      (by rw [Square.swap_mem]; exact c) (by rw [Square.swap_mem]; exact d)


set_option maxHeartbeats 900000

theorem adj_reduce (r : AdjGoal) (hn : Normalized P) (hv : Selection P V)
    (h : Adjacent P V) : False := by
  obtain ⟨C,F,p⟩ := frame_exists hn hv
  rcases h with hm | hm | hm | hm
  · have hl := (free_iff_missing (P:=P) (V:=V) (i:=Cycle.L)).mpr (by rw [hm]; decide)
    have h0 := (free_iff_missing (P:=P) (V:=V) (i:=Cycle.B)).mpr (by rw [hm]; decide)
    have h1 := (fixed_iff (P:=P) (V:=V) p Cycle.T).mpr (by rw [hm]; decide)
    have h2 := (fixed_iff (P:=P) (V:=V) p Cycle.R).mpr (by rw [hm]; decide)
    apply Front.adj p r
    all_goals simp [Fixed, Free, mid,signR] at hl h0 h1 h2 ⊢
    all_goals tauto
  · have hl := (free_iff_missing (P:=P) (V:=V) (i:=Cycle.R)).mpr (by rw [hm]; decide)
    have h0 := (free_iff_missing (P:=P) (V:=V) (i:=Cycle.B)).mpr (by rw [hm]; decide)
    have h1 := (fixed_iff (P:=P) (V:=V) p Cycle.T).mpr (by rw [hm]; decide)
    have h2 := (fixed_iff (P:=P) (V:=V) p Cycle.L).mpr (by rw [hm]; decide)
    apply Front.adj p.flipX r
    all_goals simp [Fixed, Free, mid,signR] at hl h0 h1 h2 ⊢
    all_goals tauto
  · have hl := (free_iff_missing (P:=P) (V:=V) (i:=Cycle.R)).mpr (by rw [hm]; decide)
    have h0 := (free_iff_missing (P:=P) (V:=V) (i:=Cycle.T)).mpr (by rw [hm]; decide)
    have h1 := (fixed_iff (P:=P) (V:=V) p Cycle.B).mpr (by rw [hm]; decide)
    have h2 := (fixed_iff (P:=P) (V:=V) p Cycle.L).mpr (by rw [hm]; decide)
    apply Front.adj p.flipX.flipY r
    all_goals simp [Fixed, Free, mid,signR] at hl h0 h1 h2 ⊢
    all_goals tauto
  · have hl := (free_iff_missing (P:=P) (V:=V) (i:=Cycle.L)).mpr (by rw [hm]; decide)
    have h0 := (free_iff_missing (P:=P) (V:=V) (i:=Cycle.T)).mpr (by rw [hm]; decide)
    have h1 := (fixed_iff (P:=P) (V:=V) p Cycle.B).mpr (by rw [hm]; decide)
    have h2 := (fixed_iff (P:=P) (V:=V) p Cycle.R).mpr (by rw [hm]; decide)
    apply Front.adj p.flipY r
    all_goals simp [Fixed, Free, mid,signR] at hl h0 h1 h2 ⊢
    all_goals tauto

theorem opp_reduce (r : OppGoal) (hn : Normalized P) (hv : Selection P V)
    (h : Opposite P V) : False := by
  obtain ⟨C,F,p⟩ := frame_exists hn hv
  rcases h with hm | hm
  · have hl := (free_iff_missing (P:=P) (V:=V) (i:=Cycle.L)).mpr (by rw [hm]; decide)
    have h0 := (free_iff_missing (P:=P) (V:=V) (i:=Cycle.R)).mpr (by rw [hm]; decide)
    have h1 := (fixed_iff (P:=P) (V:=V) p Cycle.T).mpr (by rw [hm]; decide)
    have h2 := (fixed_iff (P:=P) (V:=V) p Cycle.B).mpr (by rw [hm]; decide)
    apply Front.opp p r
    all_goals simp [Fixed, Free, mid,signR] at hl h0 h1 h2 ⊢
    all_goals tauto
  · have hl := (free_iff_missing (P:=P) (V:=V) (i:=Cycle.B)).mpr (by rw [hm]; decide)
    have h0 := (free_iff_missing (P:=P) (V:=V) (i:=Cycle.T)).mpr (by rw [hm]; decide)
    have h1 := (fixed_iff (P:=P) (V:=V) p Cycle.R).mpr (by rw [hm]; decide)
    have h2 := (fixed_iff (P:=P) (V:=V) p Cycle.L).mpr (by rw [hm]; decide)
    apply Front.opp p.swap r
    all_goals simp [Fixed, Free, mid,signR] at hl h0 h1 h2 ⊢
    all_goals tauto

end SixCover
