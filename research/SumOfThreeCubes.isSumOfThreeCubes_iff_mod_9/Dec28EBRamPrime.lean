import Dec28EBTanGcd

/-! A ramified Eisenstein prime whose square is exactly minus three. -/
namespace ThreeCubesResearch.FixedGrid

open NormGrid EisensteinResidual QuadraticAlgebra

def rho : Eis := ⟨1,2⟩

theorem rho_sq : rho^2 = -3 := by
  apply QuadraticAlgebra.ext <;> norm_num [rho,pow_succ]

theorem rho_dvd (z : Eis) : rho∣z ↔ 3∣z.re+z.im := by
  constructor
  · rintro ⟨w,rfl⟩
    refine ⟨w.re-w.im,?_⟩
    simp only [rho,re_mul,im_mul]
    ring
  rintro ⟨k,h⟩
  refine ⟨⟨2*k-z.re,k-z.re⟩,?_⟩
  apply QuadraticAlgebra.ext <;> simp only [rho,re_mul,im_mul] <;> omega

theorem rho_int (k : ℤ) : rho∣(k:Eis) ↔ 3∣k := by simp [rho_dvd]

theorem rho_prime : Prime rho := by
  refine ⟨fun h => ?_,fun h => ?_,?_⟩
  · have g := congrArg re h
    norm_num [rho] at g
  · have g := (rho_dvd 1).mp h.dvd
    norm_num at g
  intro u v t
  rw [rho_dvd,rho_dvd]
  apply Int.prime_three.dvd_or_dvd
  rw [rho_dvd] at t
  have q : (u.re+u.im)*(v.re+v.im)=(u*v).re+(u*v).im+3*(u.im*v.im) := by
    simp only [re_mul,im_mul]
    ring
  rw [q]
  exact dvd_add t (dvd_mul_right ..)

#print axioms rho_prime

end ThreeCubesResearch.FixedGrid
