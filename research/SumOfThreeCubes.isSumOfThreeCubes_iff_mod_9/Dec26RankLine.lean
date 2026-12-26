import Dec26RankExclude

/-! No restriction on the quadratic or linear coefficients of a
cubic parametrization meeting the flex at parameter infinity. -/
namespace ThreeCubesResearch.RankLine

def Pencil (n : ℚ) : Prop :=
  ∃ i j s w l u v a b c p q r t₀ : ℚ, w ≠ 0 ∧ a*t₀^2+b*t₀+c ≠ 0 ∧
    ∀ t : ℚ, (i*t^2+j*t+s)^3 + 3*(i*t^2+j*t+s)*(w*t^3+l*t^2+u*t+v)^2 +
      4*(p*t^2+q*t+r)^3 = 4*n*(a*t^2+b*t+c)^3

set_option maxHeartbeats 2400000 in
theorem constant_sum {n i j s w l u v a b c p q r : ℚ} (hw : w ≠ 0)
    (h : ∀ t : ℚ, (i*t^2+j*t+s)^3 + 3*(i*t^2+j*t+s)*(w*t^3+l*t^2+u*t+v)^2 +
      4*(p*t^2+q*t+r)^3 = 4*n*(a*t^2+b*t+c)^3) : i=0 ∧ j=0 := by
  have hi : i=0 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hw)
    linear_combination (h (-4)-8*h (-3)+28*h (-2)-56*h (-1)+70*h 0-56*h 1+
      28*h 2-8*h 3+h 4)/120960
  subst i
  refine ⟨rfl,?_⟩
  apply mul_right_cancel₀ (pow_ne_zero 2 hw)
  linear_combination (-h (-3)+7*h (-2)-21*h (-1)+35*h 0-35*h 1+21*h 2-7*h 3+h 4)/15120

theorem translate {n : ℚ} (hn : ∀ z : ℚ, z^3 ≠ n) (hp : Pencil n) : Flex n := by
  obtain ⟨i,j,s,w,l,u,v,a,b,c,p,q,r,t₀,hw,hd,h⟩ := hp
  obtain ⟨hi,hj⟩ := constant_sum hw h
  subst i j
  simp only [zero_mul,zero_add] at h
  have hs : s ≠ 0 := by
    intro h0
    apply hn ((p*t₀^2+q*t₀+r)/(a*t₀^2+b*t₀+c))
    rw [div_pow, div_eq_iff (pow_ne_zero 3 hd)]
    rw [h0] at h
    linear_combination h t₀/4
  let k := -l/(3*w)
  refine ⟨s,w,(3*w*k^2+2*l*k+u)/w,(w*k^3+l*k^2+u*k+v)/w,
    a,a*k^2+b*k+c,p,p*k^2+q*k+r,2*a*k+b,2*p*k+q,hs,hw,?_⟩
  intro t
  have hc : 3*w*k+l=0 := by unfold k; field_simp; ring
  have hw' : w*(t^3+(3*w*k^2+2*l*k+u)/w*t+(w*k^3+l*k^2+u*k+v)/w) =
      w*(t+k)^3+l*(t+k)^2+u*(t+k)+v := by
    linear_combination (norm := (field_simp; ring)) -t^2*hc
  rw [hw']
  linear_combination h (t+k)

theorem pencil_iff {n : ℚ} (hn : ∀ z : ℚ, z^3 ≠ n) :
    Pencil n ↔ ∃ x y : ℚ, 2*x^3+y^3=n := by
  rw [← flex_iff hn]
  refine ⟨translate hn,?_⟩
  rintro ⟨s,w,u,v,a,c,p,r,b,q,hs,hw,h⟩
  have hc := (flex_center hn hs hw h).2.2.2.1
  refine ⟨0,0,s,w,0,w*u,w*v,a,b,c,p,q,r,0,hw,by simpa using hc,?_⟩
  intro t
  linear_combination h t
theorem no_pencil_twenty_one : ¬ Pencil 21 := by
  intro h
  apply example_twenty_one.2
  apply translate _ h
  simpa using (exclude (p:=7) (n:=21) (by decide) (by norm_num) (by norm_num)
    (by decide +kernel)).1

end ThreeCubesResearch.RankLine
