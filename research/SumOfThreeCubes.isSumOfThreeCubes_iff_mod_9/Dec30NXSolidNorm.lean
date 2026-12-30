import Dec30NXSolidCubes

/-! A zero of the ternary cubic norm over a field supplies a cube root. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne

set_option maxHeartbeats 2000000

namespace Solid

section
variable {R : Type*} [CommRing R]

theorem resultant (D r s t : R) :
    (D*t^2-r*s)^3-D*(s^2-r*t)^3=(D*t^3-s^3)*norm3 D r s t := by
  unfold norm3
  ring

theorem section_low (D z y : R) :
    norm3 (D^3) (z^2*(2+D)) (z*(D-1)*y) ((D-1)*y^2) =
      (3*z^2)^3*D + (D*y-z)*(
        (D*y)^5*(D-1)^3+(D*y)^4*z*(D-1)^3+
        (D*y)^3*z^2*(D-1)^3+
        ((D*y)^2*z^3+(D*y)*z^4+z^5)*
          (2*(D-1)^3-3*(D+2)*(D-1)^2)) := by
  unfold norm3
  ring

theorem map_norm {T : Type*} [CommRing T] (f : R →+* T) (D r s t : R) :
    f (norm3 D r s t)=norm3 (f D) (f r) (f s) (f t) := by simp [norm3,map_ofNat]
end

theorem root_of_norm {K : Type*} [Field K] {D r s t : K}
    (e : norm3 D r s t=0) (h : r≠0 ∨ s≠0) :
    ∃ x : K, x^3=D := by
  have g := resultant D r s t
  rw [e,mul_zero,sub_eq_zero] at g
  by_cases k : s^2-r*t=0
  · have a : D*t^2-r*s=0 := by rw [k] at g; simpa using g
    have u : t≠0 := by
      intro w
      have l : s=0 := by simpa [w] using k
      have b : r=0 := by simpa [norm3,w,l] using e
      exact h.elim (· b) (· l)
    refine ⟨s/t,?_⟩
    rw [div_pow,div_eq_iff (pow_ne_zero _ u)]
    linear_combination s*k-t*a
  exact ⟨(D*t^2-r*s)/(s^2-r*t),by rw [div_pow,div_eq_iff (pow_ne_zero _ k),g]⟩

#print axioms root_of_norm
#print axioms section_low

end Solid

end ThreeCubesResearch.NX
