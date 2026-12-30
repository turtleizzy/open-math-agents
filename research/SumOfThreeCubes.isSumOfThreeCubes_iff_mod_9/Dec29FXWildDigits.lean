import Dec29FXWildLift

/-! Lift through the digit recording the normalized quotient. -/
namespace ThreeCubesResearch.FX.WildTwo
open Polynomial
local notation "F" => ZMod 3
local notation "R" => (ZMod 3)[X]
namespace Reduction

variable {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
variable (r : Reduction K) {U D Z N A H B W u d L J : K}

def digit (N A H B W u d L J : K) : Prop :=
  3*N = B^2*(4*H^3*L+A^9*B)+4*W^3-4*A*H^2*B*W^2+
    3*B*(4*(A^3*d^2+2*H^3*u*d))+9*J

theorem compute_digit (nh : r.f H ≠ 0) (nb : r.f B ≠ 0)
    (eu : U = A^3*B+9*u) (ed : D = H^3*B+9*d) (ez : Z = -A*H^2*B+3*W)
    (e : 4*(U*D^2+Z^3)+27*U^3=81*N) :
    ∃ L J : K, H^3*u+2*A^3*d+A^2*H*W=3*L ∧ digit N A H B W u d L J := by
  let j := 12*u*d^2+3*A^6*B^2*u+27*A^3*B*u^2+81*u^3
  let ll := H^3*u+2*A^3*d+A^2*H*W
  have t : 9*N = 4*B^2*H^3*ll + 3*(B^3*A^9+4*W^3-4*A*H^2*B*W^2+
      3*B*(4*(A^3*d^2+2*H^3*u*d))+9*j) := by
    rw [eu,ed,ez] at e
    apply mul_left_cancel₀ (by norm_num : (9:K) ≠ 0)
    unfold ll j
    linear_combination -e
  have m := congrArg r.f t
  simp only [map_mul,map_add,map_pow,r.cast_nine,r.cast_four,
    r.cast_three,one_mul,zero_mul,add_zero] at m
  obtain ⟨L,hL⟩ := r.ker ll ((mul_eq_zero.mp m.symm).resolve_left
    (mul_ne_zero (pow_ne_zero 2 nb) (pow_ne_zero 3 nh)))
  refine ⟨L,j,hL,?_⟩
  unfold digit
  apply mul_left_cancel₀ (by norm_num : (3:K) ≠ 0)
  rw [hL] at t
  linear_combination t

omit [IsDomain K] [CharZero K] in
theorem digit_leading (f : digit N A H B W u d L J) :
    0 = r.f B^2*(r.f H^3*r.f L+r.f A^9*r.f B)+r.f W^3-
      r.f A*r.f H^2*r.f B*r.f W^2 := by
  unfold digit at f
  simpa only [map_add,map_sub,map_mul,map_pow,r.cast_nine,r.cast_four,r.cast_three,
    one_mul,zero_mul,add_zero] using congrArg r.f f

omit [IsDomain K] [CharZero K] in
theorem shifted (f : digit N A H B W u d L J) (hb : r.f B = 1) :
    r.f H^3 ∣ (r.f W + r.f A^3)^3 - (r.f A*r.f W^2)*r.f H^2 := by
  have h := r.digit_leading f
  rw [hb] at h
  refine ⟨-r.f L,?_⟩
  rw [add_pow_char]
  linear_combination -h

theorem common {Q : K} (nq : r.f Q ≠ 0)
    (b : r.f Q ∣ r.f B) (w : r.f Q ∣ r.f W)
    (f : digit N A H B W u d L J) :
    r.f Q ∣ r.f N := by
  obtain ⟨b0,b1,hb⟩ := r.lift_mul b
  obtain ⟨w0,w1,hw⟩ := r.lift_mul w
  let a := 4*H^3*L+A^9*B
  let e := -4*A*H^2*W
  let k := 4*(A^3*d^2+2*H^3*u*d)
  have t : 3*N = B*B*a+W*W*(4*W)+B*W*e+3*B*k+9*J := by
    unfold a e k
    unfold digit at f
    linear_combination f
  apply r.peel (y:= (Q*b0^2+6*b0*b1)*a+(Q*w0^2+6*w0*w1)*(4*W)+
    (Q*b0*w0+3*b0*w1+3*b1*w0)*e+3*b0*k)
    (z:= b1^2*a+w1^2*(4*W)+b1*w1*e+b1*k+J) nq
  rw [hb] at t
  rw [hw] at t ⊢
  linear_combination t

theorem unit_common (nb : r.f B ≠ 0) (unit : IsUnit (r.f N))
    (f : digit N A H B W u d L J) : IsUnit (r.f B) := by
  have co : IsCoprime (r.f B) (r.f W) := by
    apply (gcd_isUnit_iff _ _).mp
    obtain ⟨Q,hQ⟩ := r.onto (GCDMonoid.gcd (r.f B) (r.f W))
    rw [←hQ]
    apply isUnit_of_dvd_unit _ unit
    exact r.common (hQ.symm ▸ gcd_ne_zero_of_left nb)
      (by rw [hQ];exact gcd_dvd_left _ _) (by rw [hQ];exact gcd_dvd_right _ _) f
  have div : r.f B ∣ r.f W^3 := by
    refine ⟨-(r.f B)*(r.f H^3*r.f L+r.f A^9*r.f B)+r.f A*r.f H^2*r.f W^2,?_⟩
    linear_combination -(r.digit_leading f)
  exact isUnit_of_dvd_one (co.pow_right.dvd_of_dvd_mul_left (by simpa only [mul_one] using div))

#print axioms compute_digit
#print axioms shifted
#print axioms unit_common
end Reduction
end ThreeCubesResearch.FX.WildTwo
