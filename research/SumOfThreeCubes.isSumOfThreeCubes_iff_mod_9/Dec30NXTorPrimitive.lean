import Dec30NXToric

/-! Primitive integer triples retain primitivity under cubing, and matching projective primitive points differ by a sign. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric

variable {a b c x y z : ℤ}

theorem normalize (hb : b≠0) (a c : ℤ) :
    ∃ g x y z : ℤ, g≠0 ∧ a=g*x ∧ b=g*y ∧ c=g*z ∧ Primitive x y z := by
  let d := (Int.gcd a b:ℤ)
  let g := (Int.gcd d c:ℤ)
  have hd : d∣a := Int.gcd_dvd_left _ _
  have he : d∣b := Int.gcd_dvd_right _ _
  have hf : g∣d := Int.gcd_dvd_left _ _
  obtain ⟨x,hx⟩ := hf.trans hd
  obtain ⟨y,hy⟩ := hf.trans he
  obtain ⟨z,hz⟩ := (show g∣c from Int.gcd_dvd_right _ _)
  have hg : g≠0 := by intro e; rw [e,zero_mul] at hy;exact hb hy
  refine ⟨g,x,y,z,hg,hx,hy,hz,Int.gcdA a b*Int.gcdA d c,Int.gcdB a b*Int.gcdA d c,
    Int.gcdB d c,?_⟩
  have dab : d=a*Int.gcdA a b+b*Int.gcdB a b := Int.gcd_eq_gcd_ab a b
  have gdc : g=d*Int.gcdA d c+c*Int.gcdB d c := Int.gcd_eq_gcd_ab d c
  apply mul_left_cancel₀ hg
  linear_combination -gdc-Int.gcdA d c*dab-
    Int.gcdA a b*Int.gcdA d c*hx-Int.gcdB a b*Int.gcdA d c*hy-Int.gcdB d c*hz

theorem Primitive.cube (p : Primitive x y z) : Primitive (x^3) (y^3) (z^3) := by
  obtain ⟨a,b,c,e⟩ := p
  have cp : IsCoprime (a*x+b*y) z := ⟨1,c,by linarith⟩
  obtain ⟨u,v,h⟩ := cp.pow (m:=5) (n:=3)
  refine ⟨u*a^3*((a*x)^2+5*(a*x)*(b*y)+10*(b*y)^2),
    u*b^3*((b*y)^2+5*(b*y)*(a*x)+10*(a*x)^2),v,?_⟩
  linear_combination h

theorem Primitive.eq_or_neg (p : Primitive a b c) (q : Primitive x y z)
    (hy : y≠0) (ha : a*y=b*x) (hc : c*y=b*z) :
    (a=x ∧ b=y ∧ c=z) ∨ (a= -x ∧ b= -y ∧ c= -z) := by
  obtain ⟨u,v,w,e⟩ := q
  obtain ⟨i,j,k,h⟩ := p
  let t := u*a+v*b+w*c
  have eb : b=t*y := by
    unfold t
    linear_combination -u*ha-w*hc-b*e
  have ea : a=t*x := by
    apply mul_right_cancel₀ hy
    linear_combination ha+x*eb
  have ec : c=t*z := by
    apply mul_right_cancel₀ hy
    linear_combination hc+z*eb
  have unit : IsUnit t := isUnit_of_dvd_one
    ⟨i*x+j*y+k*z,by linear_combination -h+i*ea+j*eb+k*ec⟩
  rcases Int.isUnit_iff.mp unit with f|f
  · left
    simpa [f] using And.intro ea (And.intro eb ec)
  right
  simpa [f] using And.intro ea (And.intro eb ec)

#print axioms normalize
#print axioms Primitive.cube
#print axioms Primitive.eq_or_neg
end Toric

end ThreeCubesResearch.NX
