import Dec26GUCovariant

/-! For a squarefree pair sum prime to three, one divisibility on a
quadratic covariant replaces the congruence on the Jacobian. -/

namespace ThreeCubesResearch.GUCovariant

open BinaryCubicValues

theorem hessian {n s A B C D u v m : ℤ}
    (sq : Squarefree (3*s))
    (pt : Cubic n s A B C D u v m)
    (dv : 3*m^2*s ∣ H A B C D u v) :
    ∃ x y z : ℤ, x+y= -s ∧ x^3+y^3+z^3=n := by
  have ns := right_ne_zero_of_mul sq.ne_zero
  obtain ⟨nm,disc⟩ := pt
  obtain ⟨z,hz⟩ := dv
  have id := covariants A B C D u v
  rw [hz,mul_assoc 27,disc] at id
  let q := 9*m^3*s^2
  have nq : q≠0 :=
    mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero 3 nm)) (pow_ne_zero 2 ns)
  have big : 3*s*(G A B C D u v)^2 = (4*z^3-s^3-4*n)*q^2 := by
    dsimp [q]
    linear_combination -3*s*id
  have nq' : (q:ℚ)≠0 := by exact_mod_cast nq
  have small : ((3*s:ℤ):ℚ)*((G A B C D u v:ℚ)/q)^2=((4*z^3-s^3-4*n:ℤ):ℚ) := by
    rw [div_pow,←mul_div_assoc,div_eq_iff (pow_ne_zero 2 nq')]
    exact_mod_cast big
  obtain ⟨r,hr⟩ := squarefree_root sq small
  rw [hr] at small
  have er : 3*s*r^2=4*z^3-s^3-4*n := by exact_mod_cast small
  apply build (z:=z) (r:=r) (by omega)
  have par : 2 ∣ s^2+3*r^2 := by
    apply sq.dvd_of_squarefree_of_mul_dvd_mul_left
    exact ⟨3*(z^3-n),by linear_combination 3*er⟩
  obtain ⟨p,hp⟩ := Int.two_dvd_mul_add_one s
  obtain ⟨w,hw⟩ := Int.two_dvd_mul_add_one r
  have pp : 2 ∣ s^2+s := ⟨p,by linear_combination hp⟩
  have ww : 2 ∣ r^2+r := ⟨w,by linear_combination hw⟩
  omega

theorem represented {n s A B C D u v : ℤ}
    (sq : Squarefree (3*s))
    (rep : form A B C D u v=s)
    (disc : discriminant A B C D=s*(s^3+4*n))
    (dv : 3*s ∣ H A B C D u v) :
    ∃ x y z : ℤ, x+y= -s ∧ x^3+y^3+z^3=n :=
  hessian (A:=A) (B:=B) (C:=C) (D:=D) (u:=u) (v:=v) (m:=1) sq
    ⟨by decide, by rw [rep,disc]; ring⟩ (by simpa using dv)

/-- Select a direction annihilating the gradient at primes dividing
3s. Its quadratic congruence uses the Hessian. -/
theorem singular_direction {n s A B C D u v : ℤ}
    (sq : Squarefree (3*s))
    (rep : form A B C D u v=s)
    (disc : discriminant A B C D=s*(s^3+4*n))
    (du : 3*s ∣ 3*A*u^2+2*B*u*v+C*v^2)
    (dv : 3*s ∣ B*u^2+2*C*u*v+3*D*v^2) :
    ∃ x y z : ℤ, x+y= -s ∧ x^3+y^3+z^3=n := by
  apply represented sq rep disc
  obtain ⟨g,hg⟩ := du
  obtain ⟨h,hh⟩ := dv
  have bez : u*g+v*h=1 := by
    apply mul_left_cancel₀ sq.ne_zero
    unfold form at rep
    linear_combination -u*hg-v*hh+3*rep
  refine ⟨-(3*A*u*h^2+B*(v*h^2-2*u*g*h)+
    C*(u*g^2-2*v*g*h)+3*D*v*g^2),?_⟩
  unfold H
  have hyp : 3*s=(3*A*u^2+2*B*u*v+C*v^2)*u+
      (B*u^2+2*C*u*v+3*D*v^2)*v := by
    unfold form at rep
    linear_combination -3*rep
  have det : (3*A*u^2+2*B*u*v+C*v^2)*h-
      (B*u^2+2*C*u*v+3*D*v^2)*g=0 := by
    linear_combination h*hg-g*hh
  rw [hyp]
  linear_combination ((3*A*u^2+2*B*u*v+C*v^2)*h-
      (B*u^2+2*C*u*v+3*D*v^2)*g)*det -
    (u*g+v*h+1)*((B^2-3*A*C)*u^2+(B*C-9*A*D)*u*v+(C^2-3*B*D)*v^2)*bez

#print axioms hessian
#print axioms represented
#print axioms singular_direction

end ThreeCubesResearch.GUCovariant
