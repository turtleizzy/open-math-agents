import FixedSourcePolarContent

/-! At a unit source and a prime of smooth reduction, a common polar zero
is a direction through a cancelling pair, and all higher lifts in that
residue class are forced. -/
namespace ThreeCubesResearch.FixedSourcePolarLifts
variable {R : Type*} [CommRing R]

theorem product (a b c y z : R) (l : a^3+b^2*y+c^2*z=0)
    (m : a^3+b*y^2+c*z^2=0) (f : a^3+y^3+z^3=0) :
    z*(z-c)*(b*z-c*y)=0 := by
  linear_combination b*(f-m)-y*(m-l)

private theorem cancel {u x : R} (unit : IsUnit u) (h : u*x=0) : x=0 := by
  obtain ⟨v,hv⟩ := unit
  rw [←hv] at h
  simpa [←mul_assoc] using congrArg (fun z:R => (↑v⁻¹:R)*z) h

theorem lift {a b c y z : R} (uy : IsUnit y) (uc : IsUnit (z-c)) (uz : IsUnit (b*z-c*y))
    (l : a^3+b^2*y+c^2*z=0) (m : a^3+b*y^2+c*z^2=0) (f : a^3+y^3+z^3=0) :
    y=b ∧ z=0 ∧ a^3+b^3=0 := by
  have p := product a b c y z l m f
  have zz : z=0 := cancel (uc.mul uz) (by linear_combination p)
  rw [zz] at l m f
  have yb : y=b := sub_eq_zero.mp (cancel (uy.pow 2) (by linear_combination f-m : y^2*(y-b)=0))
  exact ⟨yb,zz,by rw [yb] at f;linear_combination f⟩

section
variable {K : Type*} [Field K]

theorem residual_classes {a b c y z : K} (au : a≠0) (bu : b≠0)
    (old : a^3+b^3+c^3≠0) (l : a^3+b^2*y+c^2*z=0)
    (m : a^3+b*y^2+c*z^2=0) (f : a^3+y^3+z^3=0) :
    (y=b ∧ z=0 ∧ a^3+b^3=0) ∨ (y=0 ∧ z=c ∧ a^3+c^3=0) := by
  have prod := product a b c y z l m f
  rcases (mul_eq_zero.mp prod) with s | s
  · rcases (mul_eq_zero.mp s) with t | t
    · rw [t] at f m
      have fac : y^2*(y-b)=0 := by linear_combination f-m
      rcases mul_eq_zero.mp fac with h | h
      · have yz : y=0 := (pow_eq_zero_iff two_ne_zero).mp h
        rw [yz] at f
        exact False.elim (pow_ne_zero 3 au (by linear_combination f))
      · have e := sub_eq_zero.mp h
        exact Or.inl ⟨e,t,by rw [e] at f;linear_combination f⟩
    · have eq := sub_eq_zero.mp t
      rw [eq] at f m
      have fac : y^2*(y-b)=0 := by linear_combination f-m
      rcases mul_eq_zero.mp fac with h | h
      · have yz : y=0 := (pow_eq_zero_iff two_ne_zero).mp h
        exact Or.inr ⟨yz,eq,by rw [yz] at f;linear_combination f⟩
      · exact False.elim (old (sub_eq_zero.mp h ▸ f))
  · let k := y/b
    have a1 : y=k*b := (div_mul_cancel₀ y bu).symm
    have a2 : z=k*c := by dsimp [k];field_simp;linear_combination s
    rw [a1,a2] at l m
    have h : (k-1)*a^3=0 := by linear_combination k*l-m
    have ke := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (pow_ne_zero 3 au))
    rw [ke] at l
    exact False.elim (old (by linear_combination l))
end

/-- First jets around an old pair whose cube sum is already divisible
by the chosen modulus. The displayed coefficients are integral. -/
theorem deformation {a b c S k u v w : R} (sum : a^3+b^3=k*S) :
    (a+k*u)^3+(b+k*v)^3+(k*w)^3=
      k*(S+3*(a^2*u+b^2*v)+k*(3*a*u^2+3*b*v^2)+k^2*(u^3+v^3+w^3)) ∧
    a*(a+k*u)^2+b*(b+k*v)^2+c*(k*w)^2=
      k*(S+2*(a^2*u+b^2*v)+k*(a*u^2+b*v^2+c*w^2)) ∧
    a^2*(a+k*u)+b^2*(b+k*v)+c^2*(k*w)=k*(S+a^2*u+b^2*v+c^2*w) := by
  constructor
  · linear_combination sum
  · constructor <;> linear_combination sum

#print axioms lift
#print axioms residual_classes
#print axioms deformation
end ThreeCubesResearch.FixedSourcePolarLifts
