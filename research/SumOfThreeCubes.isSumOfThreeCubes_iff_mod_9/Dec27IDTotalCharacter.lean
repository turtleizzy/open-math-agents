import Mathlib

/-! The ordinate character and its three independent valuation rows. -/
namespace ThreeCubesResearch.ID.TotalDen

variable {R : Type*} [CommRing R]

theorem tate_row (a b c s k : R) (hs : a+b+c=2*s) (hk : a*b*c=k) :
    let x := -b*c
    let y := b*x
    y^2-2*s*x*y-k*y=x^3 := by
  dsimp only
  linear_combination b^3*c^2*hs - b^2*c*hk

theorem line_poly (x l m s k : R) :
    x^3-((l*x+m)^2-2*s*x*(l*x+m)-k*(l*x+m)) =
    x^3-(l^2-2*s*l)*x^2+(k*l+2*s*m-2*l*m)*x-(m^2-k*m) := by ring

theorem line_product (a b c l m s k : R)
    (h1 : a+b+c=l^2-2*s*l)
    (h2 : a*b+b*c+c*a=k*l+2*s*m-2*l*m)
    (h3 : a*b*c=m^2-k*m) :
    (l*a+m)*(l*b+m)*(l*c+m)=m^3 := by
  linear_combination l*m^2*h1+l^2*m*h2+l^3*h3

theorem through_origin (a b l k : R) (h : a*b=k*l) :
    (l*a)*(l*b)=k*l^3 := by linear_combination l^2*h

theorem character_test {a b c : ZMod 3}
    (h : a • ((1,1,0) : ZMod 3 × ZMod 3 × ZMod 3) +
      b • ((0,2,0) : ZMod 3 × ZMod 3 × ZMod 3) +
      c • ((1,1,1) : ZMod 3 × ZMod 3 × ZMod 3)=0) :
    a=0 ∧ b=0 ∧ c=0 := by
  have ht : ∀ a b c : ZMod 3,
      a+c=0 → a+2*b+c=0 → c=0 → a=0 ∧ b=0 ∧ c=0 := by decide +kernel
  apply ht
  · simpa [smul_eq_mul] using congrArg Prod.fst h
  · simpa [smul_eq_mul,mul_comm] using congrArg (fun x => x.2.1) h
  · simpa [smul_eq_mul] using congrArg (fun x => x.2.2) h

#print axioms tate_row
#print axioms line_poly
#print axioms line_product
#print axioms through_origin
#print axioms character_test
end ThreeCubesResearch.ID.TotalDen
