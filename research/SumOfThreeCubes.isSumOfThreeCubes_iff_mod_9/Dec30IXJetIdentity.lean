import Mathlib

/-! Exact identities for the quadratic interpolation law and its first derivatives. -/
namespace ThreeCubesResearch.IX.Jet

section

variable {K : Type*} [CommRing K]

def result (a b c d e : K) := a*e^2-b*d*e+c*d^2

/-- Replacing the numerator by its mark error leaves the resultant unchanged. -/
theorem residual (a b c d e S T : K) :
    result (a-S*d) (b-S*e-T*d) (c-T*e) d e = result a b c d e := by
  unfold result
  ring

/-- Cancellation of a common factor at the distinguished direction. -/
theorem cancel (k d₀ f b c e : K) :
    result (f*k) b c (f*d₀) e = f*(k*e^2-b*d₀*e+c*d₀*(f*d₀)) := by
  unfold result
  ring

/-- Exact decomposition at a direction with numerator value M and derivative N. -/
theorem split (a b c d e M N X Y : K) (hm : a=M*d) (hn : b=M*e+N*d) :
    d^2*(a*X^2+b*X*Y+c*Y^2)
      = d^2*(d*X+e*Y)*(M*X+N*Y)+result a b c d e*Y^2 := by
  rw [hm,hn]
  unfold result
  ring

/-- The curvature coefficient has numerator the resultant. -/
theorem curve (a b c d e M N : K) (hm : a=M*d) (hn : b=M*e+N*d) :
    result a b c d e = d^2*(c-N*e) := by
  rw [hm,hn]
  unfold result
  ring

def change (a b c d e a' b' c' d' e' P l Q X Y : K) :=
    (a*(P*X+l*Y)^2+b*(P*X+l*Y)*(Q*Y)+c*(Q*Y)^2)*(d'*X+e'*Y)
     - (d*(P*X+l*Y)+e*(Q*Y))*(a'*X^2+b'*X*Y+c'*Y^2)

/-- Matching the two first jets gives a quadratic factor in the cross product. -/
theorem changeJet (a b c d e a' b' c' d' e' P l Q M N X Y : K)
    (hm : a=M*d) (hn : b=M*e+N*d)
    (hm' : a'=P*M*d') (hn' : b'=P*M*e'+(l*M+Q*N)*d') :
    change a b c d e a' b' c' d' e' P l Q X Y =
    Y^2*(Q^2*(c-N*e)*(d'*X+e'*Y)
        -(c'-(l*M+Q*N)*e')*(d*(P*X+l*Y)+e*Q*Y)) := by
  unfold change
  rw [hm,hn,hm',hn']
  ring

theorem curvatureTransfer (a b c d e a' b' c' d' e' P l Q M N : K)
    (hm : a=M*d) (hn : b=M*e+N*d)
    (hm' : a'=P*M*d') (hn' : b'=P*M*e'+(l*M+Q*N)*d')
    (he : Q^2*(c-N*e)*d'=P*d*(c'-(l*M+Q*N)*e')) :
    P*d^3*result a' b' c' d' e' = Q^2*d'^3*result a b c d e := by
  rw [curve _ _ _ _ _ _ _ hm hn,curve _ _ _ _ _ _ _ hm' hn']
  linear_combination -d^2*d'^2*he

theorem lastCoefficient (a b c d e c' d' e' P l Q M N : K)
    (hm : a=M*d) (hn : b=M*e+N*d)
    (he : Q^2*(c-N*e)*d'=P*d*(c'-(l*M+Q*N)*e')) :
    P*d^3*(Q^2*(c-N*e)*e'-(c'-(l*M+Q*N)*e')*(l*d+Q*e))
      = Q^2*result a b c d e*(P*d*e'-(l*d+Q*e)*d') := by
  rw [curve _ _ _ _ _ _ _ hm hn]
  linear_combination d^2*(l*d+Q*e)*he

#print axioms residual
#print axioms cancel
#print axioms split
#print axioms curve
#print axioms changeJet
#print axioms curvatureTransfer
#print axioms lastCoefficient

end

end ThreeCubesResearch.IX.Jet
