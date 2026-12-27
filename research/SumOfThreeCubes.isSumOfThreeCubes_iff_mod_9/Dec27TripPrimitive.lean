import Dec27TripMotion

/-! Removing the cube of the third denominator in the displacement identities. -/
namespace ThreeCubesResearch.NormPell.Trip
namespace Return

variable {n A h g k T S W : ℤ} (r : Shift n A h g k T S W)
include r

theorem Shift.divides : g^2∣3*n*T ∧ k^2∣(A^3+n*h^3)*S := by
  constructor
  · apply (r.cop.pow_left (m:=2) |>.pow_right (n:=2)).dvd_of_dvd_mul_right
    exact ⟨-(A^3+n*h^3)*S,by linear_combination r.sq⟩
  apply (r.cop.symm.pow_left (m:=2) |>.pow_right (n:=2)).dvd_of_dvd_mul_right
  exact ⟨-3*n*T,by linear_combination r.sq⟩

theorem Shift.primitive :
    ∃ R : ℤ, (n*h^3-A^3)*R=n*g*T ∧ A^3∣2*n*R := by
  obtain ⟨J,hj,hd⟩ := Trip.divisibility (n:=n*h^3) (a:=A) (k:=k) (g:=g)
    (T:=T) (W:=W) rfl (by simpa only [mul_assoc] using r.lin)
  have hp : IsCoprime (h^3) (n*h^3-A^3) := by
    obtain ⟨u,v,hu⟩ := r.base.pow_left (m:=3) |>.pow_right (n:=3)
    exact ⟨v+n*u,-u,by linear_combination hu⟩
  have hq : h^3∣J := by
    apply hp.dvd_of_dvd_mul_left
    exact ⟨n*g*T,by linear_combination hj⟩
  obtain ⟨R,hr⟩ := hq
  subst J
  refine ⟨R,?_,?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 3 r.pos.ne')
    linear_combination hj
  apply (r.base.pow_left (m:=3) |>.pow_right (n:=6)).dvd_of_dvd_mul_right
  rw [show 2*n*R*h^6=2*(n*h^3)*(h^3*R) by ring]
  exact hd

#print axioms Shift.primitive

end Return
end ThreeCubesResearch.NormPell.Trip
