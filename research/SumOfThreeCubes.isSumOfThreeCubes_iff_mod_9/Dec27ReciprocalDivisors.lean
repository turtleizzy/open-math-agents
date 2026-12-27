import Dec27ReciprocalCompress

/-! Primitive divisor bounds, including the two linear congruences at the level parameter. -/
namespace ThreeCubesResearch.ReciprocalPlane.Compression

def theta (d r s t : ℤ) := J (t*U d r 1 t s) (-(s*V r 1 t s))

variable {d r s t p q f w : ℤ}

theorem theta_pos (hh : H t s d≠0) : 0<theta d r s t := by
  have e := align d r 1 t s
  rw [one_mul] at e
  have h : 0<(H t s d)^2 := sq_pos_of_ne_zero hh
  rw [←e] at h
  unfold theta J
  nlinarith only [h,sq_nonneg (t*U d r 1 t s-s*V r 1 t s)]

theorem test.divisors (h : test d r s t p q f w) (hp : IsCoprime p q) :
    p∣d ∧ q∣theta d r s t := by
  obtain ⟨_,_,hk,_,⟨X,hX⟩,_⟩ := h
  have hp' : p ∣ d*q^3 := ⟨_,hk.symm⟩
  refine ⟨hp.pow_right.dvd_of_dvd_mul_right hp',hp.symm.pow_right.dvd_of_dvd_mul_left
    (y:=p^3) ?_⟩
  let u := U d r 1 t s
  let v := V r 1 t s
  have he : K (H t s d) p f=q*(3*p*q*X^2+3*p^2*(s*v-t*u)*X)+p^3*theta d r s t := by
    have ea : t*u+s*v=H t s d := by simpa using (align d r 1 t s)
    unfold K theta J
    rw [←ea]
    unfold left at hX
    rw [show f=q*X-p*t*u by unfold u; linear_combination hX]
    unfold u v
    ring
  refine ⟨d*q^2-(3*p*q*X^2+3*p^2*(s*v-t*u)*X),?_⟩
  linear_combination hk-he

theorem test.square (h : test d r s t p q f w) :
    4*d*q^3=p*((p*H t s d)^2+3*(2*f+p*H t s d)^2) := by
  have hk := h.2.2.1
  unfold K J at hk
  linear_combination -4*hk

theorem congruences :
    (q∣left t (U d r 1 t s) p f ∧ w∣right r s (U d r 1 t s) p f) ↔
    (q∣f+p*d*t^3-p*s*t*r ∧ w∣(f-p*s^3)*r+p*d*s^2*t^2) := by
  unfold left right U
  rw [show f+p*t*(d*1*t^2-s*r)=f+p*d*t^3-p*s*t*r by ring,
    show f*r+p*s^2*(d*1*t^2-s*r)=(f-p*s^3)*r+p*d*s^2*t^2 by ring,dvd_neg]

#print axioms test.divisors
#print axioms theta_pos
#print axioms congruences
end ThreeCubesResearch.ReciprocalPlane.Compression
