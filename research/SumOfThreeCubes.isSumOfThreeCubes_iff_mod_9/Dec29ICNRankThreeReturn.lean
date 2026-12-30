import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Exact integer return condition for the normalized pair of elliptic cubics. -/

namespace ThreeCubesResearch.ICN.Line.RankThree

theorem pairing {R : Type*} [CommRing R] {a b h k K r t : R}
    (hk : r^3 = k*K) (ha : a = r*h) :
    a^3 + k*t*b^3 - 3*k = k*(K*h^3 + t*b^3 - 3) := by
  rw [ha,mul_pow,hk]
  ring

theorem saturated {x y u v : ℤ} (h : IsCoprime u v) (e : u*y = v*x) :
    ∃ j : ℤ, x = u*j ∧ y = v*j := by
  obtain ⟨a,b,h⟩ := h
  refine ⟨a*x+b*y,?_,?_⟩
  · linear_combination -x*h - b*e
  · linear_combination -y*h + a*e

theorem recover {k K r t u v q : ℤ} (hk : k ≠ 0)
    (hr : r^3 = k*K) (hdiv : ∀ z : ℤ, k ∣ z^3 → r ∣ z)
    (huv : IsCoprime u v) (hm : u^3+v^3 = k*t*q^3) :
    (∃ x y z : ℤ, x^3+y^3+z^3=3*k ∧ u*y=v*x) ↔
    (∃ h b : ℤ, K*h^3+t*b^3=3 ∧ q ∣ b) := by
  constructor
  · rintro ⟨x,y,z,e,ep⟩
    obtain ⟨j,rfl,rfl⟩ := saturated huv ep
    have hd : k ∣ z^3 := by
      refine ⟨3-t*q^3*j^3,?_⟩
      linear_combination e-j^3*hm
    obtain ⟨h,rfl⟩ := hdiv z hd
    refine ⟨h,q*j,?_,dvd_mul_right _ _⟩
    apply mul_left_cancel₀ hk
    linear_combination e-j^3*hm-h^3*hr
  · rintro ⟨h,b,e,j,rfl⟩
    refine ⟨u*j,v*j,r*h,?_,by ring⟩
    linear_combination k*e+j^3*hm+h^3*hr

#print axioms pairing
#print axioms saturated
#print axioms recover

end ThreeCubesResearch.ICN.Line.RankThree
