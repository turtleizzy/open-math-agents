import Dec28GRArtin

/-!
A nonconstant proportional correction is necessary in the first
integral disc of denominator 27. Only the residue algebra is formalized.
-/

namespace ThreeCubesResearch.GRArtin
open Polynomial

variable {K : Type*} [Field K] [CharP K 3]
variable {A P H L T s a : K[X]} {c : K}

omit [CharP K 3] in
theorem scalar (ha : 0<A.natDegree) (hp : IsCoprime A P)
    (e : A^2*s-A*P*a=0) : ∃ L, s=P*L ∧ a=A*L := by
  have hn : A≠0 := by intro t;rw [t,natDegree_zero] at ha;omega
  have h : A*s=P*a := by
    apply mul_left_cancel₀ hn
    linear_combination e
  obtain ⟨L,hL⟩ := hp.dvd_of_dvd_mul_left (show A∣P*a from ⟨s,h.symm⟩)
  exact ⟨L,mul_left_cancel₀ hn (by linear_combination h+P*hL),hL⟩

private theorem multiple_three (x : K[X]) : 3*x=0 := by
  have h : (3:K[X])=0 := by simpa using (CharP.cast_eq_zero (K[X]) 3)
  rw [h,zero_mul]

theorem next_scalar (ha : 0<A.natDegree) (hp : IsCoprime A P)
    (e : A^2*s+2*A*(A*L)*(P*L)+P*(2*A*a+(A*L)^2)=0) :
    ∃ B, s=P*B ∧ a=A*B := by
  apply scalar ha hp
  linear_combination e-multiple_three (A^2*P*L^2+A*P*a)

theorem cubic_condition (hp : IsCoprime A P)
    (e : A^2*P=(P-C c-H)^3)
    (h₃ : A∣P^2*H-P^3*L^3+T^3)
    (h₄ : A∣P^2*T-P^2*L*H) : A∣P^2*H-(C c)^3*L^3 := by
  have ht : A∣T-L*H := by
    apply (hp.pow_right (n:=2)).dvd_of_dvd_mul_left
    rwa [show P^2*(T-L*H)=P^2*T-P^2*L*H by ring]
  obtain ⟨J,hJ⟩ := ht
  have h₁ : T^3-(L*H)^3=(A*J)^3 := by rw [←hJ,sub_pow_char]
  rw [sub_pow_char,sub_pow_char] at e
  obtain ⟨N,hN⟩ := h₃
  exact ⟨N-A^2*J^3+A*P*L^3,by linear_combination hN-h₁-L^3*e⟩

theorem nonzero_scalar (ha : 0<A.natDegree) (hc : c≠0) (hp : IsCoprime A P)
    (e : A^2*P=(P-C c-H)^3)
    (h₃ : A∣P^2*H-P^3*L^3+T^3)
    (h₄ : A∣P^2*T-P^2*L*H) : L≠0 := by
  intro hL
  have h := cubic_condition hp e h₃ h₄
  rw [hL] at h
  simp only [zero_pow (by decide : 3≠0),mul_zero,sub_zero] at h
  exact obstruction ha hc e ((hp.pow_right (n:=2)).dvd_of_dvd_mul_left h)

#print axioms scalar
#print axioms next_scalar
#print axioms cubic_condition
#print axioms nonzero_scalar

end ThreeCubesResearch.GRArtin
