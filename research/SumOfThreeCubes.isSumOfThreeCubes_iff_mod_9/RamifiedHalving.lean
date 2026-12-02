module

public import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic

namespace ThreeCubesResearch.RamifiedHalving

/-- The rational half's reduced difference ratio satisfies this binary quartic. -/
public theorem shape_equation {K : Type*} [CommRing K] (d B C r s a b c : K)
    (ea : (9*d)*r*s=b*(r+s)^2) (eb : B*r*(r+s)= -3*a*s^2)
    (ec : C*s*(r+s)= -3*c*r^2) (dir : (a-b)*s=(b-c)*r) :
    (B*r^2+C*s^2)*(r+s)^2+27*d*r^2*s^2=0 := by
  linear_combination (r*(r+s))*eb+(s*(r+s))*ec+3*r*s*ea-3*r*s*(r+s)*dir

/-- Coprimality turns a rational quartic root into square divisors of three
known integers, without any search-height hypothesis. -/
public theorem square_divisors (d B C r s : ℤ) (cp : IsCoprime r s)
    (h : (B*r^2+C*s^2)*(r+s)^2+27*d*r^2*s^2=0) :
    r^2∣C ∧ s^2∣B ∧ (r+s)^2∣27*d := by
  obtain ⟨i,j,bez⟩ := cp
  have cp : IsCoprime r s := ⟨i,j,bez⟩
  have cr : IsCoprime r (r+s) := ⟨i-j,j,by linear_combination bez⟩
  have cs : IsCoprime s (r+s) := ⟨j-i,i,by linear_combination bez⟩
  refine ⟨?_,?_,?_⟩
  · have aux : r^2 ∣ C*(s^2*(r+s)^2) := ⟨-B*(r+s)^2-27*d*s^2,by linear_combination h⟩
    exact ((cp.pow_right.mul_right cr.pow_right).pow_left).dvd_of_dvd_mul_right aux
  · have aux : s^2 ∣ B*(r^2*(r+s)^2) := ⟨-C*(r+s)^2-27*d*r^2,by linear_combination h⟩
    exact ((cp.symm.pow_right.mul_right cs.pow_right).pow_left).dvd_of_dvd_mul_right aux
  · have aux : (r+s)^2 ∣ (27*d)*(r^2*s^2) := ⟨-(B*r^2+C*s^2),by linear_combination h⟩
    exact ((cr.symm.pow_right.mul_right cs.symm.pow_right).pow_left).dvd_of_dvd_mul_right aux

/-- Exact reconstruction at the prescribed u,d,w. -/
public theorem repair (d w u D B C r s v : ℤ) (rs : r+s=3*v) (dv : d=v^2*D)
    (bc : B+C= -3*D) (hb : 3*w+18*d-u=s^2*B) (hc : 3*w+9*d+u=r^2*C) :
    let S := w+9*d
    let x := S+B*r*v
    let y := S-D*r*s
    let z := S+C*s*v
    x+y+z=S ∧ x^3+y^3+z^3=w^3+3*d*(u^2-9*d*u+81*d^2) ∧
      27*(x^3+y^3+z^3)=(u+9*d)^3+(18*d-u)^3+(3*w)^3 := by
  let S := w+9*d
  let a := -B*r*v
  let b := D*r*s
  let c := -C*s*v
  have rform : r=3*v-s := by omega
  have cform : C= -3*D-B := by omega
  have eq : 3*(a+b+c)=s^2*B+r^2*C+27*d := by
    dsimp [a,b,c];rw [rform,cform,dv];ring
  have sm : a+b+c=2*S := by dsimp [S];omega
  have pr : a*b*c=d*(3*w+18*d-u)*(3*w+9*d+u) := by
    rw [hb,hc,dv];dsimp [a,b,c];ring
  have fact : (S-a)^3+(S-b)^3+(S-c)^3=S^3-3*(a*b*c) := by
    have h : c=2*S-a-b := by omega
    rw [h];ring
  rw [pr] at fact
  have target : S^3-3*(d*(3*w+18*d-u)*(3*w+9*d+u))=w^3+3*d*(u^2-9*d*u+81*d^2) := by
    dsimp [S];ring
  have se : S+B*r*v=S-a := by dsimp [a];ring
  have se' : S+C*s*v=S-c := by dsimp [c];ring
  change (S+B*r*v)+(S-b)+(S+C*s*v)=S ∧ _
  rw [se,se']
  refine ⟨by omega,fact.trans target,?_⟩
  rw [fact,target];ring

/-- Every difference s-r is a signed divisor of the same linear combination
of the two prescribed parameters. -/
public theorem shape_divisor (d w u D B C r s v : ℤ) (rs : r+s=3*v) (dv : d=v^2*D)
    (bc : B+C= -3*D) (hb : 3*w+18*d-u=s^2*B) (hc : 3*w+9*d+u=r^2*C) :
    s-r∣8*w+45*d := by
  refine ⟨4*v*B+6*D*v-D*(s-r),?_⟩
  have rform : r=3*v-s := by omega
  have cform : C= -3*D-B := by omega
  rw [dv] at hb
  rw [rform,cform,dv] at hc
  rw [rform,dv]
  nlinarith only [hb,hc]

/-- The exceptional infinite-shape case, at fixed d=8D and w=-45D. -/
public theorem exceptional_family {K : Type*} [CommRing K] (D j : K) :
    let x := D*(9+9*j-j^2)
    let y := D*(9+2*j^2)
    let z := D*(9-9*j-j^2)
    x^3+y^3+z^3=D^3*(2187+6*(j^3-27*j)^2) := by dsimp;ring

public theorem exceptional_old (D j u : ℤ) (hu : 2*u=D*(72+27*j-j^3)) :
    27*(D^3*(2187+6*(j^3-27*j)^2))=(u+72*D)^3+(144*D-u)^3+(-135*D)^3 := by
  have e : (2*u)^2=(D*(72+27*j-j^3))^2 := congrArg (·^2) hu
  linear_combination -162*D*e+23328*D^2*hu

#print axioms shape_equation
#print axioms square_divisors
#print axioms repair
#print axioms shape_divisor
#print axioms exceptional_old
end ThreeCubesResearch.RamifiedHalving
