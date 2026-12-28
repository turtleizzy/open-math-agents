import Dec27IDTotalAny

/-! The third member of the collinear triple on an integer-total curve. -/
namespace ThreeCubesResearch.ID.TotalDen

variable {K : Type*} [Field K] {d e : K}

theorem collinear_scales (hd : d≠0) (he : e≠0)
    (ha : d-1≠0) (hb : e-1≠0) (hc : d*e-1≠0) :
    let p := -e*(d-1)^2/(d*(e-1)*(d*e-1))
    let q := -d*(e-1)^2/(e*(d-1)*(d*e-1))
    let r := (d*e-1)^2/((d-1)*(e-1))
    p*q*r=1 ∧ ∃ t : K, p=1+t*(1/d-1) ∧ q=1+t*(1/e-1) ∧ r=1+t*(d*e-1) := by
  have hc' : e*d-1≠0 := by rwa [mul_comm]
  dsimp only
  refine ⟨?_,((d*e-1)^2-(d-1)*(e-1))/((d-1)*(e-1)*(d*e-1)),?_,?_,?_⟩ <;>
    field_simp <;> ring

theorem collinear_third {a b c p q r t : K}
    (hp : p*q*r=1) (ha : p=1+t*(1/d-1)) (hb : q=1+t*(1/e-1))
    (hc : r=1+t*(d*e-1)) (h : a/d+b/e+d*e*c=a+b+c) :
    (p*a+q*b+r*c=a+b+c) ∧ (p*a)*(q*b)*(r*c)=a*b*c := by
  constructor
  · rw [ha,hb,hc]
    linear_combination t*h
  · linear_combination a*b*c*hp

theorem normalized_third {D L M X Y Z : K}
    (hD : D≠0) (hL : L≠0) (hM : M≠0)
    (ha : D*L-1≠0) (hb : D*M-1≠0) :
    let a := D*L-1
    let b := D*M-1
    let c := D*L*(D*M)-1
    (-(D*M)*a^2/(D*L*b*c))*(L*X) = -M*a^2*X/(b*c) ∧
    (-(D*L)*b^2/(D*M*a*c))*(M*Y) = -L*b^2*Y/(a*c) ∧
    (c^2/(a*b))*Z=c^2*Z/(a*b) := by
  dsimp only
  refine ⟨?_,?_,?_⟩ <;> field_simp

#print axioms collinear_scales
#print axioms collinear_third
#print axioms normalized_third
end ThreeCubesResearch.ID.TotalDen
