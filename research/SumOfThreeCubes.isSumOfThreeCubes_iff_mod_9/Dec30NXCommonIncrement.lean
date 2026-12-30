import Dec30NXCommonSplit

/-! A cubic increment valid at all primes, including three. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Common

variable {m p u l r : ℤ} {X Y T : Eis}

theorem eq_dvd : EqE m X Y ↔ ∃ A : Eis, Y=X+(m:Eis)*A := by
  constructor
  · intro e
    obtain ⟨a,i⟩ := e.re.dvd
    obtain ⟨b,j⟩ := e.im.dvd
    refine ⟨⟨a,b⟩,?_⟩
    ext <;> simp <;> omega
  rintro ⟨A,rfl⟩
  have b := EqE.cast (Int.modEq_zero_iff_dvd.mpr (dvd_refl m)).symm
  simpa using (EqE.refl _ X).add (b.mul_right A)

theorem third (h : Prime p) : ∃ l r : ℤ, 3*l=p+p^2*r := by
  by_cases i : p∣3
  · obtain ⟨x,e⟩ := (h.associated_of_dvd Int.prime_three i).symm.dvd
    exact ⟨x,0,by rw [e];ring⟩
  obtain ⟨l,t,j⟩ := (h.coprime_iff_not_dvd.mpr i).symm
  exact ⟨p*l,-t,by linear_combination p*j⟩

theorem step_identity {p u l r : Eis} (a : 3*l=p+p^2*r) (A D : Eis) :
    let T := 1+p*A
    (T+u*p^2*l*D)^3=T^3+u*p^3*D+u*p^4*((r*T^2+2*A+p*A^2)*D+
      3*u*l^2*T*D^2+u^2*p^2*l^3*D^3) := by
  dsimp only
  linear_combination u*p^2*(1+p*A)^2*D*a

#print axioms eq_dvd
#print axioms third
#print axioms step_identity

end Common

end ThreeCubesResearch.NX
