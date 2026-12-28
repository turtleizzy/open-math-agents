import Dec28PairResidue

/-! The two mixed moments force both entries to vanish after clearing denominators. -/
namespace ThreeCubesResearch.PairLift

variable {x y h t k : ℤ}

theorem zero_pair (hu : Units x y) (hh : ¬3 ∣ h) (ht : ¬3 ∣ t+3*h)
    (a r s : ℤ)
    (ec : a*(r^3+s^3)*(t+3*h)=h^2*(x*r^2+y*s^2))
    (el : (x^2*r+y^2*s)*h^2*(t+3*h)=
      3*a*(t^2+2*t*h+3*h^2)*(x*r^2+y*s^2)) : r=0 ∧ s=0 := by
  by_cases z : r=0 ∧ s=0
  · exact z
  have hh' : ¬3 ∣ h^2 := fun d => hh (Int.prime_three.dvd_of_dvd_pow d)
  have e : 3 ∣ (x^2*r+y^2*s)*h^2*(t+3*h) := by
    rw [el]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
  have hr := hu.linear ((Int.prime_three.dvd_or_dvd
    ((Int.prime_three.dvd_or_dvd e).resolve_right ht)).resolve_right hh')
  have e' : 3 ∣ h^2*(x*r^2+y*s^2) := by
    rw [←ec]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hr _) _
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := hu.isotropic ((Int.prime_three.dvd_or_dvd e').resolve_left hh')
  subst r s
  have en : 3*a*(p^3+q^3)*(t+3*h)=h^2*(x*p^2+y*q^2) := by
    apply mul_left_cancel₀ (show (9:ℤ)≠0 by decide)
    linear_combination ec
  have en' : (x^2*p+y^2*q)*h^2*(t+3*h)=
      3*(3*a)*(t^2+2*t*h+3*h^2)*(x*p^2+y*q^2) := by
    apply mul_left_cancel₀ (show (3:ℤ)≠0 by decide)
    linear_combination el
  obtain ⟨e₁,e₂⟩ := zero_pair hu hh ht (3*a) p q en en'
  simp [e₁,e₂]
termination_by r.natAbs + s.natAbs
decreasing_by omega

theorem unit_case (hu : Units x y) (hk : ¬3 ∣ k) {r s : ℤ} (hh : ¬3 ∣ h)
    (e1 : r^3+s^3=3*k*(h-t)*h^2)
    (e2 : x*r^2+y*s^2=k*(t+3*h)*(h-t))
    (e3 : (x^2*r+y^2*s)*h^2=k*(t^2+2*t*h+3*h^2)*(h-t)) : h=t := by
  obtain ⟨d,⟨p,hp⟩,⟨q,hq⟩⟩ := split hu hk e1 e2 e3
  have ht : ¬3 ∣ t+3*h := by omega
  subst r s
  have ep : 1*(p^3+q^3)*(t+3*h)=h^2*(x*p^2+y*q^2) := by
    apply mul_left_cancel₀ (show (27:ℤ)≠0 by decide)
    linear_combination (t+3*h)*e1 - 3*h^2*e2
  have el : (x^2*p+y^2*q)*h^2*(t+3*h)=3*1*(t^2+2*t*h+3*h^2)*(x*p^2+y*q^2) := by
    apply mul_left_cancel₀ (show (3:ℤ)≠0 by decide)
    linear_combination (t+3*h)*e3 - (t^2+2*t*h+3*h^2)*e2
  obtain ⟨e₁,e₂⟩ := zero_pair hu hh ht 1 p q ep el
  have nz : k*(t+3*h)≠0 := mul_ne_zero (fun e => hk (e ▸ dvd_zero _))
    (fun e => ht (by rw [e]; exact dvd_zero _))
  rw [e₁,e₂] at e2
  have h0 : k*(t+3*h)*(h-t)=0 := by simpa using e2.symm
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left nz)

end ThreeCubesResearch.PairLift
