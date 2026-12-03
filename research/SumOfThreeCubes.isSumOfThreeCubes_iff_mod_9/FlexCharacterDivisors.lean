import Mathlib

/-! The signed-divisor reconstruction on a saturated plane, and the
finite residue calculation for the plane z = 0 at level 163. -/
namespace ThreeCubesResearch.FlexCharacterDivisors

theorem integer_iff_scale (n I J a b : ℤ) (bez : a*I+b*J=1) :
    (∃ x y z : ℤ, x^3+y^3+z^3=n ∧ J*z=I*(x+y)) ↔
      ∃ d w m : ℤ, n=d*m ∧ 4*m=(J^3+4*I^3)*d^2+3*J*w^2 ∧ 2 ∣ J*d+w := by
  constructor
  · rintro ⟨x,y,z,level,plane⟩
    let d := a*z+b*(x+y)
    have sum : J*d=x+y := by
      dsimp [d]
      linear_combination a*plane+(x+y)*bez
    have third : I*d=z := by
      dsimp [d]
      linear_combination -b*plane+z*bez
    refine ⟨d,x-y,J*(x^2-x*y+y^2)+I^3*d^2,?_,?_,⟨x,?_⟩⟩
    · calc
        n = x^3+y^3+z^3 := level.symm
        _ = (J*d)*(x^2-x*y+y^2)+(I*d)^3 := by rw [sum,third]; ring
        _ = _ := by ring
    · calc
        4*(J*(x^2-x*y+y^2)+I^3*d^2) =
            J*(x+y)^2+4*I^3*d^2+3*J*(x-y)^2 := by ring
        _ = _ := by rw [← sum]; ring
    · rw [sum]
      ring
  · rintro ⟨d,w,m,hd,hm,k,hk⟩
    have hw : w=2*k-J*d := by omega
    rw [hw] at hm
    refine ⟨k,J*d-k,I*d,?_,by ring⟩
    have eq : 4*(k^3+(J*d-k)^3+(I*d)^3)=4*n := by
      rw [hd]
      linear_combination -d*hm
    omega

theorem distinct_zero {K : Type*} [Field K] {r s L t n : K}
    (hL : L ≠ 0) (ht : t ≠ 0) (hrs : r^3 ≠ s^3)
    (hr : 4*n-r^3*L*t^9=0) : 4*n-s^3*L*t^9 ≠ 0 := by
  intro hs
  apply hrs
  have h : (r^3-s^3)*L*t^9=0 := by linear_combination hs-hr
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right
    (pow_ne_zero 9 ht))).resolve_right hL)

theorem level163_points :
    (11:ℤ)^3+(-3)^3=163*2^3 ∧ (17:ℤ)^3+(-8)^3=163*3^3 := by norm_num

theorem level163_residues :
    (∀ w : ZMod 19, w^2 ≠ 217 ∧ w^2 ≠ -8855) ∧
    ¬ (3:ℤ) ∣ -653 ∧ ¬ (3:ℤ) ∣ -26573 := by
  constructor
  · decide
  · norm_num

#print axioms integer_iff_scale
#print axioms distinct_zero
#print axioms level163_points
#print axioms level163_residues
end ThreeCubesResearch.FlexCharacterDivisors
