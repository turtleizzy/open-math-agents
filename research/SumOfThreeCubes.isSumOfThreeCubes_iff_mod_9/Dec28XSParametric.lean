import Dec28XSOrigins

/-!
A repeated root in a polynomial family of cubics. Either the constant
term vanishes at the parameters or the root has a rational expression.
-/
namespace ThreeCubesResearch.XS.Sparse
open MvPolynomial

variable {ι : Type*} {s : ι → ℚ_[2]} {x y z t : ℚ_[2]}
    {a b c n : ℤ}

theorem repeated {f g k d : ℚ_[2]}
    (et : f*t^3+3*g*t^2+3*k*t+d=0) (dt : f*t^2+2*g*t+k=0) :
    d=0 ∨ (2*(g^2-f*k)≠0 ∧ 2*(g^2-f*k)*t=f*d-g*k) ∨ (f≠0 ∧ f*t= -g) := by
  have rel : 2*(g^2-f*k)*t=f*d-g*k := by
    linear_combination -f*et + (f*t+g)*dt
  by_cases h : 2*(g^2-f*k)=0
  · have e : f*t+g=0 := by
      apply sq_eq_zero_iff.mp
      linear_combination f*dt+h/2
    by_cases h' : f=0
    · have g0 : g=0 := by simpa [h'] using e
      have k0 : k=0 := by simpa [h',g0] using dt
      exact Or.inl (by simpa [h',g0,k0] using et)
    · exact Or.inr (Or.inr ⟨h',eq_neg_of_add_eq_zero_left e⟩)
  · exact Or.inr (Or.inl ⟨h,rel⟩)

theorem rational_form (U V W : MvPolynomial ι ℚ)
    (ex : x=aeval s U+a*t) (ey : y=aeval s V+b*t) (ez : z=aeval s W+c*t)
    (ev : a*x^2+b*y^2+c*z^2=0) (eq : x^3+y^3+z^3=n) :
    aeval s U ^ 3 + aeval s V ^ 3 + aeval s W ^ 3=n ∨
    ∃ D N : MvPolynomial ι ℚ, aeval s D ≠ 0 ∧ aeval s D*t=aeval s N := by
  let F : MvPolynomial ι ℚ := (a:MvPolynomial ι ℚ)^3+(b:MvPolynomial ι ℚ)^3+(c:MvPolynomial ι ℚ)^3
  let G : MvPolynomial ι ℚ := (a:MvPolynomial ι ℚ)^2*U+(b:MvPolynomial ι ℚ)^2*V+
    (c:MvPolynomial ι ℚ)^2*W
  let H : MvPolynomial ι ℚ := a*U^2+b*V^2+c*W^2
  let E : MvPolynomial ι ℚ := U^3+V^3+W^3-n
  have et : aeval s F*t^3+3*aeval s G*t^2+3*aeval s H*t+aeval s E=0 := by
    rw [ex,ey,ez] at eq
    simp only [F,G,H,E,map_add,map_sub,map_mul,map_pow,map_intCast]
    linear_combination eq
  have dt : aeval s F*t^2+2*aeval s G*t+aeval s H=0 := by
    rw [ex,ey,ez] at ev
    simp only [F,G,H,map_add,map_mul,map_pow,map_intCast]
    linear_combination ev
  rcases repeated et dt with h|⟨nz,e⟩|⟨nz,e⟩
  · left
    simpa only [E,map_add,map_sub,map_pow,map_intCast,sub_eq_zero] using h
  · right
    exact ⟨2*(G^2-F*H),F*E-G*H,by simpa only [map_mul,map_sub,map_ofNat,map_pow] using nz,
      by simpa only [map_mul,map_sub,map_ofNat,map_pow] using e⟩
  · exact Or.inr ⟨F,-G,nz,by rw [map_neg,e]⟩

theorem differentiate (ind : AlgebraicIndependent ℚ s)
    (P Q R D : MvPolynomial ι ℚ)
    (h : aeval s P ^ 3 + aeval s Q ^ 3 + aeval s R ^ 3=n*aeval s D ^ 3)
    (i : ι) :
    aeval s (pderiv i P) * aeval s P ^ 2 +
      aeval s (pderiv i Q) * aeval s Q ^ 2 +
      aeval s (pderiv i R) * aeval s R ^ 2 =
      n*aeval s (pderiv i D) * aeval s D ^ 2 := by
  have he : P^3+Q^3+R^3=n*D^3 := by
    apply algebraicIndependent_iff_injective_aeval.mp ind
    simpa only [map_add,map_mul,map_pow,map_intCast] using h
  have dh := congrArg (pderiv i) he
  simp only [map_add,pderiv_pow,pderiv_mul,Derivation.map_intCast,zero_mul,zero_add] at dh
  have eq := congrArg (aeval s) dh
  norm_num only [map_add,map_mul,map_pow,map_intCast,map_natCast,map_ofNat] at eq
  linear_combination eq/3

#print axioms rational_form
#print axioms differentiate
end ThreeCubesResearch.XS.Sparse
