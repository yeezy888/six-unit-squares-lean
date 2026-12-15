import SixCover.ThreeAxis
import SixCover.Blend

noncomputable section
namespace SixCover.Opp
open Three Interp
set_option maxHeartbeats 900000

def J (x y : ℝ) := max (q x+q y) (q (x+q y))

variable {a b c d t x y u v : ℝ}

lemma q0 (h : 0 ≤ a) (k : a ≤ 1) : 0 ≤ q a := div_nonneg h (by linarith)

lemma mono (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : a ≤ x) (hy : b ≤ y) (hs : x+y ≤ 1) :
    J a b ≤ J x y := by
  have xy : x ≤ 1 := by linarith
  have yx : y ≤ 1 := by linarith
  have t := qmono hy yx
  exact max_le_max (add_le_add (qmono hx xy) t)
    (qmono (add_le_add hx t) (by linarith [qle (hb.trans hy) yx]))

lemma mix_le (h : 0 ≤ t) (k : t ≤ 1) (l : a ≤ b) (r : c ≤ d) :
    mix t a c ≤ mix t b d :=
  add_le_add (mul_le_mul_of_nonneg_left l (by linarith)) (mul_le_mul_of_nonneg_left r h)

lemma mix1 (h : 0 ≤ t) (k : t ≤ 1) (l : a ≤ 1) (r : c ≤ 1) : mix t a c ≤ 1 := by
  have g := mix_le h k l r
  unfold mix at *
  linarith only [g]

lemma convex (h : 0 ≤ t) (k : t ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (l : a+b ≤ 1) (r : c+d ≤ 1) :
    J (mix t a c) (mix t b d) ≤ mix t (J a b) (J c d) := by
  have hb' : b ≤ 1 := by linarith
  have hd' : d ≤ 1 := by linarith
  have hu := q_mix (a:=a) (b:=c) h k (by linarith) (by linarith)
  have hv := q_mix (a:=b) (b:=d) h k (by linarith) (by linarith)
  have hw : a+q b ≤ 1 := by linarith [qle hb hb']
  have hz : c+q d ≤ 1 := by linarith [qle hd hd']
  unfold J
  apply max_le
  · refine le_trans ?_ (mix_le h k (le_max_left _ _) (le_max_left _ _))
    unfold mix at *
    linarith only [hu,hv]
  · refine le_trans ?_ (mix_le h k (le_max_right _ _) (le_max_right _ _))
    refine le_trans ?_ (q_mix h k (by linarith) (by linarith))
    refine qmono ?_ (mix1 h k hw hz)
    unfold mix at *
    linarith only [hv]

@[simp] lemma Jzero (h : 0 ≤ a) (k : a ≤ 1) : J 0 a = q a ∧ J a 0 = q a := by
  have t := qle (q0 h k) ((qle h k).trans k)
  simp only [J,show q 0 = 0 by norm_num [q], zero_add,add_zero,max_eq_left t,max_self]
  simp

lemma rect (ha : 0 < a) (hb : 0 < b) (hs : a+b ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hu' : u ≤ a) (hv' : v ≤ b)
    (ha' : J a b ≤ x) (hb' : J b a ≤ x) : J (b-v) u+J (a-u) v ≤ x := by
  have sum : q a+q b ≤ x := (le_max_left _ _).trans ha'
  obtain ⟨t,ht,kt,et⟩ := param ha hu hu'
  obtain ⟨s,hs',ks,es⟩ := param hb hv hv'
  have ut : mix t a 0 = a-u := by unfold mix at *; linarith only [et]
  have vs : mix s b 0 = b-v := by unfold mix at *; linarith only [es]
  have line (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ b)
      (h₁ : J (b-y) 0+J a y ≤ x) (h₂ : J (b-y) a+J 0 y ≤ x) :
      J (b-y) u+J (a-u) y ≤ x := by
    have i := convex (a:=b-y) (b:=0) (c:=b-y) (d:=a) ht kt (by linarith) le_rfl
      (by linarith) ha.le (by linarith) (by linarith)
    have j := convex (a:=a) (b:=y) (c:=0) (d:=y) ht kt ha.le hy le_rfl hy
      (by linarith) (by linarith)
    rw [← et,show mix t (b-y) (b-y)=b-y by unfold mix;ring] at i
    rw [ut,show mix t y y=y by unfold mix;ring] at j
    have w := mix_le ht kt h₁ h₂
    unfold mix at *
    linarith only [i,j,w]
  have ja := Jzero ha.le (by linarith)
  have jb := Jzero hb.le (by linarith)
  have z : J 0 0 = 0 := by norm_num [J,q]
  have h₀ := line 0 le_rfl hb.le (by rw [sub_zero,jb.2,ja.2,add_comm]; exact sum)
    (by rw [sub_zero,z,add_zero]; exact hb')
  have h₁ := line b hb.le le_rfl (by rw [sub_self,z,zero_add]; exact ha')
    (by rw [sub_self,ja.1,jb.1]; exact sum)
  have i := convex (a:=b) (b:=u) (c:=0) (d:=u) hs' ks hb.le hu le_rfl hu
    (by linarith) (by linarith)
  have j := convex (a:=a-u) (b:=0) (c:=a-u) (d:=b) hs' ks (by linarith) le_rfl
    (by linarith) hb.le (by linarith) (by linarith)
  rw [vs,show mix s u u = u by unfold mix;ring] at i
  rw [← es,show mix s (a-u) (a-u) = a-u by unfold mix;ring] at j
  have w := mix_le hs' ks h₀ h₁
  rw [sub_self,sub_zero] at w
  unfold mix at *
  linarith only [i,j,w]


lemma Gpos (ha : 0 < a) (ha' : a < 1) : 0 < g a ∧ a+g a ≤ 1 := by
  refine ⟨div_pos (by linarith) (by positivity),?_⟩
  unfold g
  rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity : 0 < 1+a)]
  nlinarith

lemma qg (ha : 0 < a) (ha' : a < 1) : q (g a) = (1-a)/(1+3*a) := by
  have den : 0 < 2-g a := by linarith [(Gpos ha ha').2]
  unfold q
  rw [div_eq_div_iff den.ne' (by positivity : (1:ℝ)+3*a ≠ 0)]
  unfold g
  field_simp
  ring

lemma endpoints (ha : 0 < a) (ha' : a ≤ 0.415)
    (hs : x = 1-a ∧ a ≤ 1/3 ∨ x = 0.58 ∧ 1/3 ≤ a) :
    J a (g a) ≤ x ∧ J (g a) a ≤ x := by
  obtain ⟨hg,hag⟩ := Gpos ha (by linarith)
  have ha1 : 0 < 2-a := by linarith
  have h₁ : 0 < 2-(g a+q a) := by linarith only [hag,qle ha.le (by linarith)]
  have h₂ : 0 < 2-(a+q (g a)) := by linarith only [hag,qle hg.le (by linarith)]
  have id := qg ha (by linarith)
  have p₁ : q a + q (g a) ≤ x := by
    rw [id]
    unfold q
    field_simp
    rcases hs with ⟨rfl,h⟩|⟨rfl,h⟩
    · linarith only [mul_nonneg ha.le (show 0 ≤ 3*a^2-12*a+5 by nlinarith)]
    · nlinarith only [ha',h]
  have p₂ : q (g a+q a) ≤ x := by
    rw [q,div_le_iff₀ h₁]
    unfold q g
    field_simp
    rcases hs with ⟨rfl,h⟩|⟨rfl,h⟩
    · linarith only [mul_nonneg ha.le (show 0 ≤ (2-a)*(1-2*a) by
        exact mul_nonneg ha1.le (by linarith))]
    · nlinarith only [ha',h]
  have p₃ : q (a+q (g a)) ≤ x := by
    rw [q,div_le_iff₀ h₂,id]
    field_simp
    rcases hs with ⟨rfl,h⟩|⟨rfl,h⟩
    · linarith only [mul_nonneg ha.le (show 0 ≤ 3*a^2-12*a+5 by nlinarith)]
    · nlinarith only [ha',h]
  exact ⟨max_le p₁ p₃, max_le (by rw [add_comm]; exact p₁) p₂⟩

theorem obstruction {l k r S T : ℝ} (ha : 0 < a) (ha' : a ≤ 0.415)
    (hl : 0 ≤ l) (hk : 0 ≤ k) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha₁ : k+u < a) (ha₂ : l+v < g a) (hr : r < delta a)
    (hs : S ≤ J l u) (ht : T ≤ J k v)
    (area : (2-S-T)*(1-r) < 1) (diam : 2-S-T < Real.sqrt 2) : False := by
  obtain ⟨hg,hag⟩ := Gpos ha (by linarith)
  have hsum (z : ℝ) (hz : z = 1-a ∧ a ≤ 1/3 ∨ z = 0.58 ∧ 1/3 ≤ a) : S+T ≤ z := by
    obtain ⟨f,g'⟩ := endpoints ha ha' hz
    exact (add_le_add
      (hs.trans (mono hl hu (show l ≤ g a-v by linarith) le_rfl (by linarith)))
      (ht.trans (mono hk hv (show k ≤ a-u by linarith) le_rfl (by linarith)))).trans
        (rect ha hg hag hu hv (by linarith) (by linarith) f g')
  rcases le_total a (1/3) with h|h
  · have h₁ := hsum (1-a) (.inl ⟨rfl,h⟩)
    have h₂ : r < a/(1+a) := by
      refine hr.trans_le ?_
      unfold delta
      rw [div_le_div_iff₀ (by nlinarith : 0 < 1-a^2) (by positivity : 0 < 1+a)]
      linarith only [mul_nonneg (mul_nonneg ha.le (show 0 ≤ 1+a by linarith))
        (show 0 ≤ 1-3*a by linarith)]
    rw [lt_div_iff₀ (by positivity : 0 < 1+a)] at h₂
    have h₃ : 0 < 1-r := by
      by_contra! hr'
      nlinarith only [h₂,hr',ha]
    linarith only [area,h₂,mul_le_mul_of_nonneg_right h₁ h₃.le]
  · have ht' := hsum 0.58 (.inr ⟨rfl,h⟩)
    have hsq : Real.sqrt 2 < 1.42 := by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    linarith only [ht',diam,hsq]

end SixCover.Opp
