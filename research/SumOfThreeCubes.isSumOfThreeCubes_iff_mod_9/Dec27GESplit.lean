import Dec26PrimitiveBad

/-! Algebra of the quadratic family of signed cube residuals with
no inert prime factors. No analytic rank inputs used here. -/
namespace ThreeCubesResearch.GESplit

section
variable {F : Type*} [CommRing F]

def eqn (n u z T : F) := 4*(n-u^3)*z+3*T^2+u^4+8*n*u
def mark (n u z : F) := 3*u^2*z-u^3-2*n
def bad (n u : F) := u^6-20*n*u^3-8*n^2

theorem norm_identity (n u z T : F) :
    4*(n-u^3)*(n-z^3) =
    mark n u z ^ 2 + 3*(T*(u-z))^2 - (u-z)^2 * eqn n u z T := by
  unfold eqn mark
  ring

theorem mark_identity (n u z T : F) :
    4*(n-u^3)*mark n u z = bad n u - 9*u^2*T^2 + 3*u^2*eqn n u z T := by
  unfold eqn mark bad
  ring

theorem root_identity (n u z : F) :
    (u^2-2*u*z-2*z^2)^2 =
      (4*(n-u^3)*z+u^4+8*n*u) + 4*(z^3-n)*(2*u+z) := by ring

theorem split_lift (u : F) {n z T J : F} (h : z^3=n) (hj : J^2= -3)
    (ht : 3*T=J*(u^2-2*u*z-2*z^2)) :
    3*eqn n u z T=0 := by
  have h₁ := congrArg (fun x : F => x^2) ht
  rw [mul_pow J,hj,root_identity n, h,sub_self] at h₁
  unfold eqn
  linear_combination h₁

end

section
variable {F : Type*} [Field F] {n u z T : F}

theorem inert (hi : Function.Injective (fun t : F => t^3))
    (h2 : (2:F)≠0) (h3 : (3:F)≠0)
    (hp : n-u^3≠0) (hz : z^3=n) (he : eqn n u z T=0) :
    T=0 ∧ bad n u=0 := by
  have hq : PrimitiveLift.q (mark n u z + T*(u-z)) (2*(T*(u-z)))=0 := by
    unfold PrimitiveLift.q
    have h := norm_identity n u z T
    rw [he,hz,sub_self] at h
    linear_combination -h
  obtain ⟨ha,hb⟩ := PrimitiveLift.anisotropic hi h3 hq
  have hu : u-z≠0 := by
    intro e
    have h := sub_eq_zero.mp e
    exact hp (by rw [h,hz,sub_self])
  have ht := (mul_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left h2)).resolve_right hu
  rw [ht,zero_mul,add_zero] at ha
  have h := mark_identity n u z T
  rw [he,ht,ha] at h
  exact ⟨ht,by linear_combination -h⟩

end

#print axioms norm_identity
#print axioms mark_identity
#print axioms root_identity
#print axioms split_lift
#print axioms inert

end ThreeCubesResearch.GESplit
