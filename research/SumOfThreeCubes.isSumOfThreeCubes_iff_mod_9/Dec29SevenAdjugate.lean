import Dec29QuadLiftGradient
import Dec29SevenMultiple

/-! The integer adjugate transports approximate slope data to a short vector in the gradient line. -/
namespace ThreeCubesResearch.Seven

open Stride QuadLift

def adj (n D : ℤ) (A : Vec) (a b c : ℤ) : Vec :=
  ![-A 0^2*a-A 0^2*A 1*b+A 0^2*A 2*c*A 0^2,
    -A 1^2*a+(A 0^2*A 0-n*D^3)*b+A 0^2*A 2*c*A 1^2,
    A 0^2*A 2*c*A 2^2]

variable {n D G m j k B g u t : ℤ} {A X : Vec}

theorem adj_eq (h : cube A=n*D^3) (X : Vec) (i : Fin 3) :
    adj n D A (polar (axis n D A) X) (polar (base A) X) (X 2^2) i =
      A 0^2*A 2^3*(X i)^2 := by
  unfold cube at h
  fin_cases i <;> simp [adj,axis,QuadLift.base,polar]
  · linear_combination -A 0^2*X 0^2*h
  · linear_combination -A 0^2*X 1^2*h
  · ring

theorem adj_left (n D k : ℤ) (d : g∣G) (x : Same g (D • X) A) (i : Fin 3) :
    g∣adj n D A (G*m) (G*j) k i-A 0^2*A 2*k*D^2*(X i)^2 := by
  have e := (x i).pow 2
  rw [Pi.smul_apply,smul_eq_mul,mul_pow] at e
  have d' : g∣adj n D A (G*m) (G*j) k i-A 0^2*A 2*k*(A i)^2 := by
    obtain ⟨s,rfl⟩ := d
    fin_cases i
    · exact ⟨-A 0^2*s*m-A 0^2*A 1*s*j,by simp [adj];ring⟩
    · exact ⟨-A 1^2*s*m+(A 0^2*A 0-n*D^3)*s*j,by simp [adj];ring⟩
    · exact ⟨0,by simp [adj]⟩
  rw [show adj n D A (G*m) (G*j) k i-A 0^2*A 2*k*D^2*X i^2 =
    (adj n D A (G*m) (G*j) k i-A 0^2*A 2*k*A i^2)+
       A 0^2*A 2*k*(A i^2-D^2*X i^2) by ring]
  exact dvd_add d' (dvd_mul_of_dvd_right e.dvd _)

theorem adj_right (h : cube A=n*D^3)
    (x : B∣polar (axis n D A) X*(G*j)-G*m*polar (base A) X)
    (y : B∣polar (axis n D A) X*k-G*m*X 2^2) (i : Fin 3) :
    B∣polar (axis n D A) X*adj n D A (G*m) (G*j) k i-
      A 0^2*A 2^3*G*m*(X i)^2 := by
  have e := adj_eq h X i
  obtain ⟨l,hl⟩ := x
  obtain ⟨s,hs⟩ := y
  fin_cases i <;> simp [adj] at e ⊢
  · refine ⟨-A 0^2*A 1*l+A 0^2*A 2*s*A 0^2,?_⟩
    linear_combination G*m*e-A 0^2*A 1*hl+A 0^2*A 2*A 0^2*hs
  · refine ⟨(A 0^2*A 0-n*D^3)*l+A 0^2*A 2*s*A 1^2,?_⟩
    linear_combination G*m*e+(A 0^2*A 0-n*D^3)*hl+A 0^2*A 2*A 1^2*hs
  · refine ⟨A 0^2*A 2*s*A 2^2,?_⟩
    linear_combination G*m*e+A 0^2*A 2*A 2^2*hs

#print axioms adj_eq
#print axioms adj_left
#print axioms adj_right

end ThreeCubesResearch.Seven
