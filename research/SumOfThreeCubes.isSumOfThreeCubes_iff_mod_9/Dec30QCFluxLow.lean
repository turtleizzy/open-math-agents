import Dec30QCFluxDivisor

/-! The degree three identity forces a multiple of two by a rational cube. -/
namespace ThreeCubesResearch.QC

namespace Flux
open Polynomial
noncomputable section

variable {l m : ℚ} {P Q : Poly} {d h j : ℕ}

variable {p a b c n : ℚ}

private theorem peel {x : ℚ} {U : Poly}
    (e : C x + X*U=0) : x=0 ∧ U=0 := by
  have hx : x=0 := by simpa using congrArg (Polynomial.eval 0) e
  rw [hx,map_zero,zero_add] at e
  exact ⟨hx,(mul_eq_zero.mp e).resolve_left X_ne_zero⟩

set_option maxHeartbeats 1200000 in
theorem last_row (ha : a≠0) (hq : Q=C a+C b*X+C c*X^2)
    (he : E l m (X^3*C p) Q=4*C n*X^(3*3)) :
    l=0 ∧ m=0 ∧ 4*n=p^3 := by
  have e :
      C (4*a^2*(3*p+a)) +
      X*(C (12*b*a*(2*p+a)) +
      X*(C (12*(b^2*p+b^2*a+2*c*p*a+c*a^2-l*p*a^2)) +
      X*(C (4*(b^3+6*b*c*p+6*b*c*a-6*b*l*p*a+3*m*p^2*a)) +
      X*(C (12*(b^2*c-b^2*l*p+b*m*p^2+c^2*p+c^2*a-2*c*l*p*a+l^2*p^2*a)) +
      X*(C (12*(b*c^2-2*b*c*l*p+b*l^2*p^2+c*m*p^2)) +
      X*C (4*c^3-12*c^2*l*p+12*c*l^2*p^2-4*l^3*p^3+3*m^2*p^3-4*n+p^3))))))=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 (X_ne_zero (R:=ℚ)))
    unfold E cubic at he
    rw [hq] at he
    simp only [map_add,map_mul,map_pow,map_sub,map_ofNat]
    linear_combination he
  obtain ⟨e₀,e⟩ := peel e
  obtain ⟨e₁,e⟩ := peel e
  obtain ⟨e₂,e⟩ := peel e
  obtain ⟨e₃,e⟩ := peel e
  obtain ⟨e₄,e⟩ := peel e
  obtain ⟨_,e⟩ := peel e
  have e₆ := C_injective (e.trans (map_zero C).symm)
  have ap : a= -3*p := by
    have h := (mul_eq_zero.mp e₀).resolve_left (by simp [ha])
    linarith
  have hp : p≠0 := by intro z; apply ha; rw [ap,z,mul_zero]
  subst a
  have hb : b=0 := by
    have e : 36*p^2*b=0 := by linear_combination e₁
    exact (mul_eq_zero.mp e).resolve_left (by simp [hp])
  subst b
  have hc : c=3*l*p := by
    have e : 36*p^2*(c-3*l*p)=0 := by linear_combination e₂
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by simp [hp]))
  subst c
  have hm : m=0 := by
    have e : -36*p^3*m=0 := by linear_combination e₃
    exact (mul_eq_zero.mp e).resolve_left (by simp [hp])
  have hl : l=0 := by
    have e : -36*p^3*l^2=0 := by linear_combination e₄
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp e).resolve_left (by simp [hp]))
  subst m l
  refine ⟨rfl,rfl,?_⟩
  linear_combination -e₆

#print axioms last_row

end
end Flux

end ThreeCubesResearch.QC
