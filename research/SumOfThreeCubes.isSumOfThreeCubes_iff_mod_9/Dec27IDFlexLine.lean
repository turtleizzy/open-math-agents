import Dec27IDFlexTangent

/-! Line content and the denominator of the third point for the common parameter. -/
namespace ThreeCubesResearch.ID.Flex
open CubicPath CubeDescentFamily

def Lifted (n T W : ℤ) (A : Point ℤ) (k d : ℤ) (P : Vector) : Prop :=
  row n A T W 0=k*P 0 ∧ row n A T W 1=k*P 1 ∧
  row n A T W 2=k*P 2 ∧ row n A T W 3=k*d

variable {n T W m d e k l x y : ℤ} {U V P : Vector} {A B : Point ℤ}

theorem numerator (ha : On n A) (hk : k ≠ 0) (hp : Lifted n T W A k d P) :
    total P=n*d^3 := by
  have h := on ha T W
  obtain ⟨h0,h1,h2,h3⟩ := hp
  unfold On at h
  rw [h0,h1,h2,h3] at h
  apply mul_left_cancel₀ (pow_ne_zero 3 hk)
  unfold total
  linear_combination h

theorem line_content (hm : m ∣ T^3-n*W^3) (hw : IsCoprime m W)
    (hk : IsCoprime m k) (hl : IsCoprime m l)
    (hp : Lifted n T W A k d (clearedLine U V x d))
    (hq : Lifted n T W B l e (clearedLine U V y e))
    (hg : IsCoprime m (d*y-e*x)) : m ∣ (linePolynomial n U V).content := by
  obtain ⟨t,ht,hr⟩ := root hm hw
  obtain ⟨p0,p1,p2,p3⟩ := hp
  obtain ⟨q0,q1,q2,q3⟩ := hq
  exact content hr (marked A hm hw ht hk p0 p1 p2 p3) (marked B hm hw ht hl q0 q1 q2 q3) hg

theorem saving (ha : On n A) (hb : On n B) (hm : m ∣ T^3-n*W^3) (hw : IsCoprime m W)
    (hk : IsCoprime m k) (hl : IsCoprime m l) (hk' : k ≠ 0) (hl' : l ≠ 0)
    (hp : Lifted n T W A k d (clearedLine U V x d))
    (hq : Lifted n T W B l e (clearedLine U V y e))
    (hg : IsCoprime m (d*y-e*x)) (hd : d≠0) (he : e≠0)
    (hx : IsCoprime d x) (hy : IsCoprime e y) (hne : d*y-x*e≠0)
    (hV : total V ≠ 0) :
    ∃ r s : ℤ, IsCoprime s r ∧ s≠0 ∧ total (clearedLine U V r s)=n*s^3 ∧
      d*e*s*m ∣ total V := by
  obtain ⟨r,s,hc,hs,h,hdn⟩ := secant n U V hd he hx hy hne hV
    (numerator ha hk' hp) (numerator hb hl' hq)
  refine ⟨r,s,hc,hs,h,?_⟩
  rw [←dvd_abs,hdn]
  exact mul_dvd_mul ((dvd_abs _ _).mpr (dvd_refl _)) (line_content hm hw hk hl hp hq hg)

#print axioms line_content
#print axioms saving

end ThreeCubesResearch.ID.Flex
