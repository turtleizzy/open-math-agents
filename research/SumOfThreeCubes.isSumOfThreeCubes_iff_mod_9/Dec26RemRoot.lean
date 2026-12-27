import Dec26RemForms
import Dec26CuspUnit

/-! Every integer root of the residual polynomial at level 3N works.
No integrality or parity tests on its outputs are needed. -/
namespace ThreeCubesResearch.CuspRem
open SumOfThreeCubes

variable {N a b c e s : ℤ}

theorem multiple (l : ℤ) (hl : l∣6) (hs : l∣s) :
    l∣Q N a b c s+e*(s^3-12*N) := by
  have h6 : l∣18 := hl.trans (by decide)
  have h12 : l∣12 := hl.trans (by decide)
  unfold Q
  exact dvd_add (dvd_add (dvd_add ((h6.mul_right _).mul_right _) (hs.mul_right _))
    (((dvd_pow hs (by decide : 2≠0)).mul_left _).mul_right _))
    ((dvd_sub (dvd_pow hs (by decide : 3≠0)) (h12.mul_right _)).mul_left _)

theorem outputs (h : quartic N a b c e s=0) :
    ∃ x : ℤ, 3*N=x^3+(s-x)^3+P N a b c s^3 ∧
      Q N a b c s+e*(s^3-12*N)=3*(2*x-s) := by
  let z := P N a b c s
  let D := Q N a b c s+e*(s^3-12*N)
  have hh : 3*(s^3-12*N)+s*D^2+12*z^3=0 := by
    exact (quartic_eq N a b c e s).trans (by rw [h,mul_zero])
  have hd : 3∣D := by
    by_cases hs : 3∣s
    · exact multiple _ (by decide) hs
    have hh' : 3∣s*D^2 := ⟨-(s^3-12*N+4*z^3),by linear_combination hh⟩
    exact Int.prime_three.dvd_of_dvd_pow
      ((Int.prime_three.dvd_mul.mp hh').resolve_left hs)
  obtain ⟨d,hD⟩ := hd
  rw [hD] at hh
  have hl : s^3+3*s*d^2+4*z^3=12*N := by linarith
  have par : 2∣s+d := by
    by_cases hs : 2∣s
    · have ht : 2∣D := multiple _ (by decide) hs
      omega
    have he : 2∣s^2+3*d^2 := by
      apply (Int.prime_two.coprime_iff_not_dvd.mpr hs).dvd_of_dvd_mul_left
      exact ⟨2*(3*N-z^3),by linear_combination hl⟩
    obtain ⟨p,hp⟩ := Int.two_dvd_mul_add_one s
    obtain ⟨t,ht⟩ := Int.two_dvd_mul_add_one d
    have pp : 2∣s^2+s := ⟨p,by linear_combination hp⟩
    have tt : 2∣d^2+d := ⟨t,by linear_combination ht⟩
    omega
  obtain ⟨x,hx⟩ := par
  rw [show d=2*x-s by omega] at hl hD
  refine ⟨x,?_,hD⟩
  change 3*N=x^3+(s-x)^3+z^3
  apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
  linear_combination -hl

theorem solve (h : quartic N a b c e s=0) : IsSumOfThreeCubes (3*N) := by
  obtain ⟨x,hx,_⟩ := outputs h
  exact ⟨x,s-x,P N a b c s,hx⟩

#print axioms outputs
#print axioms solve

end ThreeCubesResearch.CuspRem
