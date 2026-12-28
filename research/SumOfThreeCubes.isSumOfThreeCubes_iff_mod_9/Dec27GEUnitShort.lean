import Dec27GEUnitBox

/-! Small norms in this family can be represented on the designated line. -/
namespace ThreeCubesResearch.Dec27GE.Units
variable {a b K m u v w x y z : ℤ}

theorem norm_cast :
    ((N a b K x y z : ℤ):ℝ)=N (a:ℝ) b K x y z := by
  unfold N symN
  push_cast
  rfl

theorem intercept {a b K p q r x y : ℝ} (h : Frame a b K p q r)
    (hx : |A p x y 0|≤Ht a b K) (hy : |A q x y 0|≤Ht a b K) :
    6*|x|≤K*(a+b) := by
  have hq := h.pos
  have hp := h.neg
  have h₁ := mul_le_mul_of_nonneg_left hx hq.le
  have h₂ := mul_le_mul_of_nonneg_left hy (neg_nonneg.mpr hp.le)
  have h₃ := abs_sub (q*A p x y 0) (p*A q x y 0)
  have e : q*A p x y 0-p*A q x y 0=(q-p)*x := by unfold A; ring
  have d : 0 < q-p := sub_pos.mpr (hp.trans hq)
  rw [e,abs_mul,abs_mul,abs_mul,abs_of_pos d,abs_of_pos hq,abs_of_neg hp] at h₃
  apply le_of_mul_le_mul_left _ d
  unfold Ht at h₁ h₂
  linarith only [h₁,h₂,h₃]

theorem short (ha : 1≤a) (hb : 1≤b) (hk : 16≤K)
    (hm : m≠0) (small : 256*|m|≤K^2) (hn : N a b K x y z=m) :
    ∃ s t : ℤ, F a b K s t=m ∧ 6*|s|≤K*(a+b) := by
  have ha' : (1:ℝ)≤a := by exact_mod_cast ha
  have hb' : (1:ℝ)≤b := by exact_mod_cast hb
  have hk' : (16:ℝ)≤K := by exact_mod_cast hk
  have hm' : (m:ℝ)≠0 := by exact_mod_cast hm
  have small' : 256*|(m:ℝ)|≤(K:ℝ)^2 := by exact_mod_cast small
  obtain ⟨p,q,r,h⟩ := frame ha' hb' hk'
  let H := Ht (a:ℝ) b K
  have hH : 0<H := by unfold H Ht; positivity
  have hv : N (a:ℝ) b K x y z=m := by rw [←norm_cast,hn]
  rw [product h.toRoots] at hv
  have st : State p q r m (A p x y z) (A q x y z) :=
    ⟨_,⟨x,y,z,rfl,rfl,rfl⟩,hv⟩
  obtain ⟨X,Y,Z,⟨s,t,d,rfl,rfl,rfl⟩,hs,hx,hy,hp,hq⟩ :=
    bounded h hH hm' st
  have hz := third_bound h rfl small' hs hp hq
  have he := extract h s t d hx hy hz
  subst d
  rw [←product h.toRoots,←norm_cast] at hs
  have hf : N a b K s t 0=m := by exact_mod_cast hs
  refine ⟨s,-t,?_,?_⟩
  · rw [←via_sum,neg_neg,hf]
  · rw [Int.cast_zero] at hx hy
    exact_mod_cast intercept h hx hy

theorem single (ha : 1≤a) (hb : 1≤b)
    (hk : 16≤3*u*v*w) (hs : u+v+w=0) (hd : v*a-w*b=2)
    (small : 256*|m|≤(3*u*v*w)^2) (hn : N a b (3*u*v*w) x y z=m) :
    ∃ X Y Z : ℤ, X^3+Y^3+Z^3=m := by
  by_cases hm : m=0
  · exact ⟨0,0,0,by simp [hm]⟩
  obtain ⟨s,t,hf,_⟩ := short ha hb hk hm small hn
  exact ⟨_,_,_,(transfer hs hd s t).trans hf⟩

end ThreeCubesResearch.Dec27GE.Units
#print axioms ThreeCubesResearch.Dec27GE.Units.norm_cast
#print axioms ThreeCubesResearch.Dec27GE.Units.intercept
#print axioms ThreeCubesResearch.Dec27GE.Units.short
#print axioms ThreeCubesResearch.Dec27GE.Units.single
