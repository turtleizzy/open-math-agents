import Dec27NormSquare
import Dec27CurveTest

/-! Specialization of the universal identity to the integer equation. -/

namespace ThreeCubesResearch.NormSquare
open SumOfThreeCubes CurveScale

variable {D V G H t r : ℚ} {n U z : ℤ}

theorem pair (hU : U ≠ 0) (hdiv : U ∣ n-z^3)
    (he : (U:ℚ)^3+3*U*t^2=4*(n-(z:ℚ)^3)) : IsSumOfThreeCubes n := by
  let x := ((U:ℚ)+t)/2
  let y := ((U:ℚ)-t)/2
  have hs : x+y=U := by unfold x y; ring
  obtain ⟨Q,hQ⟩ := hdiv
  have hq : (n:ℚ)-z^3=U*(Q:ℚ) := by exact_mod_cast hQ
  have hxy : x^2-x*y+y^2=Q := by
    apply mul_left_cancel₀ (show (U:ℚ) ≠ 0 by exact_mod_cast hU)
    unfold x y
    linear_combination he/4+hq
  obtain ⟨a,b,hx,hy⟩ := pair_integral hs hxy
  have h : x^3+y^3+(z:ℚ)^3=n := by
    linear_combination (x+y)*hxy+Q*hs-hq
  rw [hx,hy] at h
  exact ⟨a,b,z,by exact_mod_cast h.symm⟩

theorem extract (hd : D ≠ 0) (hz : V=D*z) (hu : G=D*U)
    (hr : r^2=G) (hdiv : U ∣ n-z^3)
    (he : 4*V^3+G^3+3*H^2 = 4*((n:ℚ)*D^3)) : IsSumOfThreeCubes n := by
  by_cases h0 : U=0
  · rw [h0,zero_dvd_iff,sub_eq_zero] at hdiv
    exact ⟨0,0,z,by simpa using hdiv⟩
  have hU : (U:ℚ) ≠ 0 := by exact_mod_cast h0
  have hr' := hr.trans hu
  have hnr : r ≠ 0 := fun e => (mul_ne_zero hd hU) (by rw [←hr',e]; norm_num)
  apply pair (t:=H/(D*r)) h0 hdiv
  rw [hz,hu] at he
  have h : (D^3:ℚ)*(3*U*(H/(D*r))^2)=3*H^2 := by
    field_simp
    rw [hr']
    ring
  apply mul_left_cancel₀ (pow_ne_zero 3 hd)
  linear_combination he+h

theorem solution {a b c A B C M W e : ℚ} (h : Coeff (n:ℚ) a b c A B C M W)
    (he : M=1-3*e) (hd : scale a b B M e ≠ 0)
    (hz : third a A e W=scale a b B M e*z)
    (hu : square a A e=scale a b B M e*U)
    (hr : IsSquare (square a A e))
    (hdiv : U ∣ n-z^3) : IsSumOfThreeCubes n := by
  obtain ⟨r,hr⟩ := hr
  exact extract hd hz hu (show r^2=square a A e by rw [hr,sq]) hdiv (h.identity he)

#print axioms solution

end ThreeCubesResearch.NormSquare
