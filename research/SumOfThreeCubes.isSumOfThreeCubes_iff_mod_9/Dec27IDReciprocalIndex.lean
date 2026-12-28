import Dec27IDReciprocal

/-! A single congruence modulo nine times the cube of z
lifts a quadratic form to a multiple of 27 z⁶. -/
namespace ThreeCubesResearch.ID.Reciprocal

variable {s z h U V d e a b : ℤ}

private theorem cop (hs : IsCoprime s (3*z)) : IsCoprime (9*z^3) (s^4) := by
  have co : IsCoprime ((3*z)^3) (s^4) := hs.symm.pow_left.pow_right
  exact co.of_isCoprime_of_dvd_left ⟨3,by ring⟩

theorem partner (hs : IsCoprime s (3*z)) (hp : U*V=M s z h)
    (ha : e*U-d*s^4=9*z^3*a) : 9*z^3 ∣ d*V-e*s^4 := by
  apply (cop hs).dvd_of_dvd_mul_left
  refine ⟨e*(s^5+3*(s^2-h)*z^3)-a*V,?_⟩
  unfold M at hp
  linear_combination -V*ha+e*hp

theorem index (hz : z≠0) (hp : U*V=M s z h)
    (ha : e*U-d*s^4=9*z^3*a) (hb : d*V-e*s^4=9*z^3*b) :
    s^4*(e*a+d*b-s*d*e)=3*z^3*((s^2-h)*d*e-3*a*b) := by
  apply mul_left_cancel₀ (show 9*z^3≠0 by positivity)
  unfold M at hp
  linear_combination -(e*s^4+9*z^3*b)*ha-e*U*hb+d*e*hp

theorem evaluate (ha : e*U-d*s^4=9*z^3*a) (hb : d*V-e*s^4=9*z^3*b) :
    Q s z U V e d=9*z^3*(e*a+d*b-s*d*e) := by
  unfold Q B
  linear_combination e*ha+d*hb

theorem quantized (hs : IsCoprime s (3*z)) (hz : z≠0) (hp : U*V=M s z h)
    (he : 9*z^3 ∣ e*U-d*s^4) : 27*z^6 ∣ Q s z U V e d := by
  obtain ⟨a,ha⟩ := he
  obtain ⟨b,hb⟩ := partner hs hp ha
  have co : IsCoprime (3*z^3) (s^4) :=
    (cop hs).of_isCoprime_of_dvd_left ⟨3,by ring⟩
  obtain ⟨j,hj⟩ := co.dvd_of_dvd_mul_left ⟨_,index hz hp ha hb⟩
  exact ⟨j,by rw [evaluate ha hb,hj];ring⟩

theorem lattice_discriminant {A B' m : ℤ} (hz : z≠0) (hp : U*V=M s z h)
    (ha : Q s z U V 1 m=27*z^6*A) (hb : 2*V*m-B s z=3*z^3*B') :
    B'^2-4*A*(3*V)=3*(4*h-s^2) := by
  have hi := (basis hp m 1 1).2
  rw [ha,hb] at hi
  apply mul_left_cancel₀ (show 9*z^6≠0 by positivity)
  linear_combination hi

#print axioms partner
#print axioms index
#print axioms evaluate
#print axioms quantized
#print axioms lattice_discriminant

end ThreeCubesResearch.ID.Reciprocal
