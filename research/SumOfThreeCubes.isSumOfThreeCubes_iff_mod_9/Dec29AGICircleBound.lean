import Dec29AGICircle

/-!
The integral change of parameters and the three quadratic equations used
in the elementary enumeration of nontrivial points. Real estimates appear
in Dec29AGICircle.md.
-/

namespace ThreeCubesResearch.AGI.Circle

def H (a b : ℤ) := a^2+a*b+b^2
def C (a b : ℤ) := (a-b)*(3*H a b-(a+b)^2)
def G (a b n q t : ℤ) :=
  (N a b)^2*q^2 + C a b*t*q + H a b*t^2 - n*H a b*q
def quadratic (r d w n q : ℤ) :=
  (w^2-4*n*q+3*q^2*r^2)*d^2 - 8*w*q*r^2*d + (3*w^2-12*n*q+q^2*r^2)*r^2

theorem centered {a b e n X Y : ℤ}
    (seed : a^3+b^3=n*e^3) (h : circle a b e n X Y=0) :
    a*b*(a+b)*N (e*X-a) (e*Y-b)+H a b*(a^2*(e*X-a)+b^2*(e*Y-b))=0 := by
  unfold circle N at h
  unfold N H
  linear_combination e*h+(e*((a-b)*X+b*Y)-(a^2+b^2))*seed

theorem decompose {a b U V J : ℤ} (nz : a*b ≠ 0) (cop : IsCoprime a b)
    (h : a*b*(a+b)*J+H a b*(a^2*U+b^2*V)=0) :
    ∃ L t : ℤ, U=b*(L+b*t) ∧ V=a*(L-a*t) ∧
      (a+b)*(J+H a b*L)=0 := by
  have a2 : IsCoprime a (b*b) := cop.mul_right cop
  have b2 : IsCoprime b (a*a) := cop.symm.mul_right cop.symm
  have hu : b ∣ U := by
    apply (b2.mul_right b2).dvd_of_dvd_mul_left
    refine ⟨-(a*(a+b)*J+a^2*(a+b)*U+b*H a b*V),?_⟩
    unfold H at *
    linear_combination h
  have hv : a ∣ V := by
    apply (a2.mul_right a2).dvd_of_dvd_mul_left
    refine ⟨-(b*(a+b)*J+b^2*(a+b)*V+a*H a b*U),?_⟩
    unfold H at *
    linear_combination h
  obtain ⟨u,hu⟩ := hu
  obtain ⟨v,hv⟩ := hv
  have eq : (a+b)*J + H a b*(a*u+b*v)=0 := by
    apply mul_left_cancel₀ nz
    linear_combination h-H a b*(a^2*hu+b^2*hv)
  have cm : IsCoprime (a+b) a := by
    obtain ⟨i,j,ij⟩ := cop
    exact ⟨j,i-j,by linear_combination ij⟩
  have dt : a+b ∣ u-v := by
    apply ((cm.mul_right cm).mul_right cm).dvd_of_dvd_mul_left
    refine ⟨-(J+a*b*u+(a^2+b^2)*v),?_⟩
    unfold H at eq
    linear_combination eq
  obtain ⟨t,ht⟩ := dt
  refine ⟨u-b*t,t,?_,?_,?_⟩
  · linear_combination hu
  · linear_combination hv-a*ht
  · linear_combination eq+b*H a b*ht

theorem parameter {a b e n X Y L t r : ℤ}
    (seed : a^3+b^3=n*e^3) (cop : IsCoprime e b) (nz : a+b ≠ 0)
    (hu : r*(e*X-r*a)=b*(L+b*t)) (hv : r*(e*Y-r*b)=a*(L-a*t))
    (div : e^2 ∣ b*X-a*Y) :
    ∃ q : ℤ, n*L+N a b*q=0 := by
  have d : e^3 ∣ (a+b)*L := by
    have c2 : IsCoprime e (b*b) := cop.mul_right cop
    have c3 : IsCoprime (e^3) (b*b) := by
      rw [pow_succ,pow_two]
      exact (c2.mul_left c2).mul_left c2
    apply c3.dvd_of_dvd_mul_left
    obtain ⟨u,du⟩ := div
    refine ⟨a*r*u+n*(L-a*t),?_⟩
    linear_combination a*r*e*du-a*b*hu+a^2*hv+(L-a*t)*seed
  obtain ⟨j,hj⟩ := d
  refine ⟨-j,?_⟩
  apply mul_left_cancel₀ nz
  unfold N
  linear_combination n*hj-j*seed

theorem reduce {a b n L t q r : ℤ} (nz : N a b ≠ 0)
    (h : N (b*(L+b*t)) (a*(L-a*t))+r^2*H a b*L=0)
    (hq : n*L+N a b*q=0) : G a b (r^2*n) q (n*t)=0 := by
  apply mul_left_cancel₀ nz
  unfold G C H N at *
  linear_combination n^2*h-
    ((a^2-a*b+b^2)*(n*L-(a^2-a*b+b^2)*q)+
      n*(r^2*(a^2+a*b+b^2)-(a-b)*(3*(a^2+a*b+b^2)-(a+b)^2)*t))*hq

theorem square {a b n t q : ℤ} (h : G a b n q t=0) :
    (2*H a b*t+q*C a b)^2+3*q^2*a^2*b^2*(a+b)^2=4*n*q*(H a b)^2 := by
  unfold G C H N at *
  linear_combination 4*(a^2+a*b+b^2)*h

theorem roots {a b n t q : ℤ} (h : G a b n q t=0) :
    quadratic (a+b) (a-b) (2*t+3*q*(a-b)) n q=0 ∧
    quadratic a (a+2*b) (2*t+q*(3*a-2*b)) n q=0 ∧
    quadratic b (-2*a-b) (2*t+q*(2*a-3*b)) n q=0 := by
  unfold G C H N at h
  unfold quadratic
  refine ⟨?_,?_,?_⟩ <;> linear_combination 16*h

#print axioms centered
#print axioms decompose
#print axioms parameter
#print axioms reduce
#print axioms square
#print axioms roots

end ThreeCubesResearch.AGI.Circle
