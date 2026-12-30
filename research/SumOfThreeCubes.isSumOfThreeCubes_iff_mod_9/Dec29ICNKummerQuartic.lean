import Dec29ICNKummerProduce

/-! The second elliptic factor and the explicitly marked point. -/

namespace ThreeCubesResearch.ICN.Kummer

def quarticY (n r u U : ℚ) := U*u^2-n+2*r^2*u
def line (n r u U : ℚ) := (U^2-r^2)*u+2*r^2*U+2*n

theorem change (n r u U : ℚ) :
    u^2*((line n r u U)^2-4*(A n r)^2-2*n*(U+r)^3) =
    (U^2-r^2)*((quarticY n r u U)^2-Z n r u) := by
  unfold line A quarticY Z
  ring

def onE (c x y : ℚ) := 2*y^2=2+c*x^3

theorem factor (n r X V : ℚ) (h : onE (n*A n r) X V) :
    (2*A n r*V)^2-4*(A n r)^2-2*n*((A n r*X-r)+r)^3=0 := by
  unfold onE at h
  linear_combination 2*(A n r)^2*h

theorem quartic {n r u X V : ℚ} (h : onE (n*A n r) X V)
    (hu : line n r u (A n r*X-r)=2*A n r*V)
    (hU : (A n r*X-r)^2-r^2≠0) :
    (quarticY n r u (A n r*X-r))^2=Z n r u := by
  have e := change n r u (A n r*X-r)
  rw [hu,factor n r X V h,mul_zero] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left hU)

theorem mark (n r : ℚ) (hr : r ≠ 0) :
    let X := 2/r^2
    let V := (2*n-r^3)/r^3
    onE (n*A n r) X V ∧
    line n r r (A n r*X-r)=2*A n r*V ∧
    quarticY n r r (A n r*X-r)=A n r ∧
    (A n r*X-r)^2-r^2=4*A n r*(n-2*r^3)/r^4 := by
  dsimp [onE,line,quarticY,A]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring

theorem finite_inverse {n r u k a z : ℚ}
    (ha : a ≠ 0) (h : a*M n r u k=3*k*Z n r u)
    (hz : k*(z-u)=(r-u)*a) :
    3*Z n r u*(z-r)*(z-u)^2+A n u*(a^3*(r-u)^3-4*A n r*(z-u)^3)=0 := by
  unfold M R at h
  apply mul_left_cancel₀ ha
  rw [mul_zero]
  linear_combination (z-u)^3*h +
    (3*Z n r u*(z-u)^2-a*A n u*
      ((k*(z-u))^2+k*(z-u)*((r-u)*a)+((r-u)*a)^2))*hz

#print axioms change
#print axioms factor
#print axioms quartic
#print axioms mark
#print axioms finite_inverse
end ThreeCubesResearch.ICN.Kummer
