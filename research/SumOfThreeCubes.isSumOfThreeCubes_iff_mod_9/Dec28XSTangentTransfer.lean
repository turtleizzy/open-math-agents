import Dec28XSParametric

/-! Differentiating the cubic identity transfers tangency to every exceptional direction. -/
namespace ThreeCubesResearch.XS.Sparse
open MvPolynomial

variable {ι : Type*} [Fintype ι] {s : ι → ℚ_[2]} {x y z t : ℚ_[2]}
    {a b c n U V W : ℤ} {f g h : ι → ℤ}

noncomputable def numerator (D N : MvPolynomial ι ℚ) (U a : ℤ) (f : ι → ℤ) :
    MvPolynomial ι ℚ := D*formPoly ℚ U f+a*N

theorem eval_numerator {D N : MvPolynomial ι ℚ} (dn : aeval s D*t=aeval s N)
    (ex : x=origin U f s+a*t) :
    aeval s (numerator D N U a f) = aeval s D*x := by
  rw [numerator,map_add,map_mul,map_mul,map_intCast,form_value,←dn,ex]
  ring

theorem deriv_numerator (D N : MvPolynomial ι ℚ) (i : ι)
    (ex : x=origin U f s+a*t) :
    aeval s (pderiv i (numerator D N U a f)) =
    aeval s (pderiv i D)*x + aeval s D * f i+
      (aeval s (pderiv i N)-aeval s (pderiv i D)*t)*a := by
  simp only [numerator,map_add,pderiv_mul,form_deriv,Derivation.map_intCast,
    zero_mul,zero_add,map_mul,map_intCast,form_value,ex]
  ring

theorem transfer (ind : AlgebraicIndependent ℚ s)
    (ex : x=origin U f s+a*t) (ey : y=origin V g s+b*t) (ez : z=origin W h s+c*t)
    (ev : a*x^2+b*y^2+c*z^2=0) (eq : x^3+y^3+z^3=n) :
    Represented n ∨ ∀ i, f i*x^2+g i*y^2+h i*z^2=0 := by
  have r := rational_form (s:=s) (a:=a) (b:=b) (c:=c) (t:=t)
    (formPoly ℚ U f) (formPoly ℚ V g) (formPoly ℚ W h)
    (by rw [form_value]; exact ex) (by rw [form_value]; exact ey)
    (by rw [form_value]; exact ez) ev eq
  rcases r with e|⟨D,N,nd,dn⟩
  · rw [form_value,form_value,form_value] at e
    exact Or.inl (zero_origin ind e)
  have px := eval_numerator dn ex
  have py := eval_numerator dn ey
  have pz := eval_numerator dn ez
  right
  intro i
  have de := differentiate (n:=n) ind (numerator D N U a f)
    (numerator D N V b g) (numerator D N W c h) D (by
      rw [px,py,pz]
      linear_combination (aeval s D)^3*eq) i
  rw [px,py,pz,deriv_numerator D N i ex,deriv_numerator D N i ey,
    deriv_numerator D N i ez] at de
  apply mul_left_cancel₀ (pow_ne_zero 3 nd)
  linear_combination de-(aeval s D)^2*(aeval s (pderiv i D))*eq -
    (aeval s D)^2*(aeval s (pderiv i N)-aeval s (pderiv i D)*t)*ev

#print axioms transfer
end ThreeCubesResearch.XS.Sparse
