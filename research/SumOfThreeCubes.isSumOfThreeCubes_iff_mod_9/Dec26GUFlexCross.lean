import Dec26GUFlexScale

/-! Integer linear coordinates for the rotation. An auxiliary norm
bounds the split denominator even at the prime two. -/

namespace ThreeCubesResearch.GUFlex
open Flex

variable {a b h g d y C V : ℤ} {k w c v : ℚ}

structure Cross (b X Y C H V G : ℤ) : Prop where
  reduced : IsCoprime X b
  gap : X^2+X*Y+Y^2=b^2*(C-H)
  first : (C+H)*X+H*Y= -b*G
  second : (C-H)*X+(2*C+H)*Y=b*V

theorem Scale.cross (s : Scale a b d y k) (j : Join h g c v k w) (r : Reduced a b w)
    (hc : (C:ℚ)=d^2*c) (hv : (V:ℚ)=d^3*v) :
    Cross b (a*d) y C (d^2*h) V (d^3*g) := by
  refine ⟨r.cp.mul_left (r.cp.of_isCoprime_of_dvd_left s.div),?_,?_,?_⟩
  · have e : b^2*C=form b d a y h := by
      apply (Int.cast_inj (α:=ℚ)).mp
      rw [Int.cast_mul,Int.cast_pow,hc,s.form_eq j r]
      ring
    unfold form at e
    linear_combination -e
  · apply (Int.cast_inj (α:=ℚ)).mp
    push_cast
    rw [hc,s.eq,←r.eq]
    linear_combination (b:ℚ)*d^3*j.linear.1
  · apply (Int.cast_inj (α:=ℚ)).mp
    push_cast
    rw [hc,hv,s.eq,←r.eq]
    linear_combination (b:ℚ)*d^3*j.linear.2

variable {X Y H G : ℤ}

theorem Cross.bound (e : Cross b X Y C H V G) : b∣C^2+C*H+H^2 := by
  apply (show IsCoprime b (X^2) from e.reduced.symm.pow_right).dvd_of_dvd_mul_right
  refine ⟨H^2*b*(C-H)-G*(C*X-H*Y),?_⟩
  linear_combination (C*X-H*Y)*e.first+H^2*e.gap

theorem Cross.residue (e : Cross b X Y C H V G) :
    (C^2+C*H+H^2)*X^2=b*(H^2*b*(C-H)-G*(C*X-H*Y)) := by
  linear_combination (C*X-H*Y)*e.first+H^2*e.gap

theorem Join.denominator (j : Join h g c v k w) (r : Reduced a b w) :
    ∃ d y C V : ℤ, Scale a b d y k ∧ (C:ℚ)=d^2*c ∧ IsCoprime C d ∧
      (V:ℚ)=d^3*v ∧ V^2=4*C^3-(4*h^3+3*g^2)*d^6 ∧
      Cross b (a*d) y C (d^2*h) V (d^3*g) ∧
      b∣C^2+C*(d^2*h)+(d^2*h)^2 ∧
      ∀ p : ℕ, p.Prime → (p:ℤ)∣b → p%3=1 := by
  obtain ⟨t,l⟩ := j.lift r
  obtain ⟨d,y,s⟩ := l.scale r
  obtain ⟨C,hc,_,cp⟩ := s.point j r
  obtain ⟨V,hv,eq⟩ := j.companion hc
  have e := s.cross j r hc hv
  exact ⟨d,y,C,V,s,hc,cp,hv,eq,e,e.bound,fun _ hp dv => l.split r hp dv⟩

#print axioms Cross.bound
#print axioms Join.denominator

end ThreeCubesResearch.GUFlex
