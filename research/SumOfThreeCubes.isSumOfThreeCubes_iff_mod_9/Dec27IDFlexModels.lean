import Dec27IDFlexThree

/-! The common denominator test on the short equations of the three pencils. -/
namespace ThreeCubesResearch.ID.FlexThree

variable {n s w z : ℚ}

theorem three_short (he : 3*s*w^2+s^3+4*z^3=4*n) (hs : s≠0) :
    let xp := -12*s*z
    let yp := 36*s^2*w
    let bp := 432*s^3*(4*n-s^3)
    let xf := 12*(n-z^3)/s
    let yf := 36*(n-z^3)*w/s
    let bf := -432*(n-z^3)^2
    let xr := 12*n/s
    let yr := 36*n*w/s
    let br := -432*n^2*(1+4*(z/s)^3)
    (yp^2=xp^3+bp ∧ (4*n-s^3)*yp^2=3*s*w^2*bp) ∧
    (yf^2=xf^3+bf ∧ -(s^3)*yf^2=3*s*w^2*bf) ∧
    (yr^2=xr^3+br ∧ -(s^3+4*z^3)*yr^2=3*s*w^2*br) := by
  dsimp only
  rw [show n=(3*s*w^2+s^3+4*z^3)/4 by linarith]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> field_simp <;> ring

theorem good_equation {K : Type*} [Field K] [CharZero K] {u v x y p l b : K}
    (hp : p^4=3) (hl : l^6=b) (hb : b≠0)
    (hx : x=l^2*(p^2*u-1)) (hy : y=l^3*p^3*v) (he : y^2=x^3+b) :
    v^2=u^3-p^2*u^2+u ∧ y^2=b*p^6*v^2 := by
  refine ⟨?_,by rw [hy,←hl]; ring⟩
  apply mul_left_cancel₀ (show b*p^6≠0 from mul_ne_zero hb
    (pow_ne_zero _ (by rintro rfl; norm_num at hp)))
  rw [←hl,hx,hy] at he
  rw [←hl]
  linear_combination he - (l^6*p^2*u*(1-p^2*u))*hp

#print axioms three_short
#print axioms good_equation
end ThreeCubesResearch.ID.FlexThree
