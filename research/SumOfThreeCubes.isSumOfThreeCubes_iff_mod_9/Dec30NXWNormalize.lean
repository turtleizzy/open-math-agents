import Mathlib

/-! Primitive projective normalization of polynomial triples and their cubes. -/

namespace ThreeCubesResearch.NX
open Polynomial

set_option maxHeartbeats 2000000

namespace RigidCube

def Primitive (x y z : ℚ[X]) : Prop := ∃ i j k : ℚ[X], i*x+j*y+k*z=1

variable {a b c x y z : ℚ[X]}

theorem normalize (hb : b≠0) (a c : ℚ[X]) :
    ∃ g x y z : ℚ[X], g≠0 ∧ a=g*x ∧ b=g*y ∧ c=g*z ∧ Primitive x y z := by
  let d := EuclideanDomain.gcd a b
  let g := EuclideanDomain.gcd d c
  have hd : d∣a := EuclideanDomain.gcd_dvd_left _ _
  have he : d∣b := EuclideanDomain.gcd_dvd_right _ _
  have hf : g∣d := EuclideanDomain.gcd_dvd_left _ _
  obtain ⟨x,hx⟩ := hf.trans hd
  obtain ⟨y,hy⟩ := hf.trans he
  obtain ⟨z,hz⟩ := (show g∣c from EuclideanDomain.gcd_dvd_right _ _)
  have hg : g≠0 := by intro e;rw [e,zero_mul] at hy;exact hb hy
  let m := EuclideanDomain.gcdA a b
  let n := EuclideanDomain.gcdB a b
  let u := EuclideanDomain.gcdA d c
  let v := EuclideanDomain.gcdB d c
  refine ⟨g,x,y,z,hg,hx,hy,hz,m*u,n*u,v,?_⟩
  have dab : d=a*m+b*n := EuclideanDomain.gcd_eq_gcd_ab a b
  have gdc : g=d*u+c*v := EuclideanDomain.gcd_eq_gcd_ab d c
  apply mul_left_cancel₀ hg
  linear_combination -gdc-u*dab-m*u*hx-n*u*hy-v*hz

theorem Primitive.cube (p : Primitive x y z) : Primitive (x^3) (y^3) (z^3) := by
  obtain ⟨a,b,c,e⟩ := p
  have cp : IsCoprime (a*x+b*y) z := ⟨1,c,by linear_combination e⟩
  obtain ⟨u,v,h⟩ := cp.pow (m:=5) (n:=3)
  refine ⟨u*a^3*((a*x)^2+5*(a*x)*(b*y)+10*(b*y)^2),
    u*b^3*((b*y)^2+5*(b*y)*(a*x)+10*(a*x)^2),v,?_⟩
  linear_combination h

theorem relative (hb : b≠0) (h : a*b^2=x^3) (k : c*b^2=z^3) :
    ∃ u i j l : ℚ[X], a=u*i^3 ∧ b=u*j^3 ∧ c=u*l^3 := by
  obtain ⟨g,i,j,l,_,e,p,q,r⟩ := normalize hb x z
  obtain ⟨m,n,t,f⟩ := r.cube
  have i' : a*b^2=g^3*i^3 := by rw [h,e,mul_pow]
  have j' : b*b^2=g^3*j^3 := by rw [p];ring
  have l' : c*b^2=g^3*l^3 := by rw [k,q,mul_pow]
  let u := m*a+n*b+t*c
  have r : u*b^2=g^3 := by
    unfold u
    linear_combination m*i'+n*j'+t*l'+g^3*f
  refine ⟨u,i,j,l,?_,?_,?_⟩ <;> apply mul_right_cancel₀ (pow_ne_zero 2 hb)
  · linear_combination i'-i^3*r
  · linear_combination j'-j^3*r
  linear_combination l'-l^3*r

#print axioms normalize
#print axioms relative
end RigidCube

end ThreeCubesResearch.NX
