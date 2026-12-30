import Dec29ICNKummerResidue

/-! Two further specializations of the same formulas and the rational
duplication function detecting the finitely many torsion exceptions. -/

namespace ThreeCubesResearch.ICN.Kummer

theorem radial (n r k s a : ℚ)
    (h : a*(3*n+R n r k)=3*k*n) :
    a*M n r 0 k = 3*k*Z n r 0 ∧
    (s/n)*(A n 0*(a+2*k)-3*a*0^2*(r-0)) * n = n*(s*(a+2*k)) := by
  constructor
  · unfold M Z A
    linear_combination n*h
  · by_cases hn : n = 0
    · simp [hn]
    · unfold A
      field_simp
      ring

theorem vertical_id {n r k u s Y a d : ℚ} (hm : a*M n r u k=3*k*Z n r u)
    (hd : 3*d*Y=s*(A n u*(a+2*k)-3*a*u^2*(r-u))) :
    3*d*Y*M n r u k =
      s*k*(9*Z n r u*(n-r*u^2)+2*(A n u)^2*R n r k) := by
  unfold M A at *
  linear_combination (3*Z n r u+(n-u^3)*R n r k)*hd+s*(n-u^3-3*u^2*(r-u))*hm

theorem vertical (n r k s : ℚ) (hr : r ≠ 0) (h : R n r k=k^3*s^2) :
    let t := k*s/(3*r)
    r-R n r k/(3*r^2)=r-3*k*t^2 ∧
    k*s*(1-2*R n r k/(9*r^3))=3*r*t-6*k*t^3 ∧
    k^3-9*k*r^2*t^2+4*r^3=4*n := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [h]; field_simp
  · rw [h]; field_simp; ring
  · unfold R A at h
    field_simp
    linear_combination 9*h

theorem duplication (c x y : ℚ) (_hc : c≠0) (hy : y≠0)
    (h : onE c x y) :
    let X := (3*c*x^2/(4*y))^2/(c/2)-2*x
    let t := c*x^3/2
    64*(t+1)^3*(c*X^3/2)=t*(t-8)^3 := by
  have ex : c*x^3=2*y^2-2 := by unfold onE at h;linear_combination -h
  have ed : (3*c*x^2/(4*y))^2/(c/2)-2*x=x*(y^2-9)/(4*y^2) := by
    field_simp
    linear_combination 18*x*ex
  dsimp only
  rw [ed,ex]
  field_simp
  linear_combination 64*y^6*(y^2-9)^3*ex

#print axioms radial
#print axioms vertical_id
#print axioms vertical
#print axioms duplication
end ThreeCubesResearch.ICN.Kummer
