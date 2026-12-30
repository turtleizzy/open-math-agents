import Dec30NXSolidLarge

/-! Lifting the free parameter through the remaining integral denominator. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne

set_option maxHeartbeats 2000000

namespace Solid

variable {n h K D t d m a : ℤ} {Y : Eis}

theorem supply (k : K=h*Y.norm) (nd : D=n-K) (cm : IsCoprime a m) (nz : m≠0)
    (na : a≠0) (da : a∣d) (q : d^3 ≡ D [ZMOD m]) (s : Supported a D)
    (l : 3*d*(K*t)∣m*a) (j : K*t∣m) (H : ℤ) :
    ∃ X : Eis, ∃ z : ℤ, mark Y ≡ mark X [ZMOD t] ∧ z^3+h*X.norm=n ∧ H < |z| := by
  obtain ⟨r,e⟩ := s.solve na
  obtain ⟨v,u,w,g⟩ := arbitrarily cm.symm nz na 0 (-r)
    (max (max 0 (-d)) (2*K*d+2*K^2+2*|K| * H))
  have l1 : m∣D+v^3+d*(3*v^2-d^2) := by
    rw [←Int.modEq_zero_iff_dvd]
    have l' := ((q.symm.add (u.symm.pow 3)).add
      ((((u.symm.pow 2).mul_left 3).sub_right (d^2)).mul_left d))
    exact l'.trans (by ring_nf <;> exact Int.ModEq.refl _)
  have l2 : a∣D+v^3+d*(3*v^2-d^2) := by
    rw [←Int.modEq_zero_iff_dvd]
    have l' := (e.symm.add (w.symm.pow 3)).add
      ((Int.modEq_zero_iff_dvd.mpr da).mul_right (3*v^2-d^2))
    exact l'.trans (by ring_nf <;> exact Int.ModEq.refl _)
  obtain ⟨y,b⟩ := l.trans (cm.symm.mul_dvd l1 l2)
  obtain ⟨x,f⟩ := j.trans (dvd_mul_of_dvd_right (show m∣v by simpa using u.dvd) (v+d))
  have c : n=K+(v+d)^3+v^3-3*(v+d)^2*v+3*d*(K*t*y) := by
    linear_combination b-nd
  exact large (A:=⟨x,y⟩) k (K*t*y) H f rfl c (by omega) (by omega) (by omega)

#print axioms supply

end Solid

end ThreeCubesResearch.NX
