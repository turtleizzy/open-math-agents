import Dec30LFForward

/-! At invertible values of the level and derivative, contact is a system of three linear equations. -/
namespace ThreeCubesResearch.LF

open scoped Classical
set_option maxHeartbeats 1800000

noncomputable section

variable {R : Type*} [CommRing R]


variable {n t a b c x y z : R}

theorem reverse_linear (f : dual n t a b c=0)
    (u : IsUnit (den n t a b c)) (h : den n t a b c*x=num n t a b c) :
    n*a = t*x^2 := by
  apply (u.pow 2).mul_right_inj.mp
  rw [mul_comm _ (n*a),←dual_square f,←h]
  ring

theorem forward_linear (g : n=x^3+y^3+z^3)
    (p : n*a=t*x^2) (q : n*b=t*y^2) (r : n*c=t*z^2) (e : IsUnit n) :
    den n t a b c*x=num n t a b c := by
  apply sub_eq_zero.mp
  exact (e.pow 7).mul_right_inj.mp (by rw [mul_zero];exact dual_forward g p q r)

theorem contact_iff (g : n=x^3+y^3+z^3) (e : IsUnit n)
    (f : dual n t a b c=0) (u : IsUnit (den n t a b c)) :
    (n*a=t*x^2 ∧ n*b=t*y^2 ∧ n*c=t*z^2) ↔
    (den n t a b c*x=num n t a b c ∧ den n t a b c*y=num n t b c a ∧
      den n t a b c*z=num n t c a b) := by
  constructor
  · rintro ⟨p,q,r⟩
    refine ⟨forward_linear g p q r e,?_,?_⟩
    · rw [den_rotate]
      exact forward_linear (by rw [g];ring) q r p e
    rw [den_rotate,den_rotate n t b c a]
    exact forward_linear (by rw [g];ring) r p q e
  rintro ⟨p,q,r⟩
  refine ⟨reverse_linear f u p,?_,?_⟩
  · rw [dual_rotate] at f
    rw [den_rotate] at u q
    exact reverse_linear f u q
  rw [dual_rotate,dual_rotate n t b c a] at f
  rw [den_rotate,den_rotate n t b c a] at u r
  exact reverse_linear f u r

#print axioms contact_iff

end
end ThreeCubesResearch.LF
